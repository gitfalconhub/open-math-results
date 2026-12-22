import SharpFollow

/- The certificate checks two finite claims. The possible initial states
   are covered by the proposed periodic tails after a bounded burn-in.
   Each of those tails satisfies the recurrence on one common period. -/
namespace BCert.SharpGrid

abbrev Catalogue := List (Word × ℕ)
def InList (v : Stream) (cat : Catalogue) : Prop := ∃ x ∈ cat, Pattern v x.1 x.2

private def matching (b : ℕ) (h : ℕ → ℕ) (d : Candidate) : List ℕ → ℕ
  | [] => full b
  | j::js =>
      (if d.seed b j then h j else full b ^^^ h j) &&& matching b h d js

private def cover (b : ℕ) (h : ℕ → ℕ) : List Candidate → ℕ
  | [] => 0
  | d::ds => matching b h d (List.range b) ||| cover b h ds

variable {a b x t s T : ℕ} {u v : Stream} {w : Word} {d : Candidate}

private theorem match_ok (h : ℕ → ℕ) (hx : x < 2^b) (js : List ℕ)
    (eq : (matching b h d js).testBit x = true) :
    ∀ j∈js, (h j).testBit x = d.seed b j := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [matching,Nat.testBit_and,Bool.and_eq_true] at eq
    have head := eq.1
    rw [List.forall_mem_cons]
    refine ⟨?_,ih eq.2⟩
    cases e : d.seed b j with
    | true => simpa [e] using head
    | false =>
      simp only [e,Bool.false_eq_true,if_false,Nat.testBit_xor,full,
        Nat.testBit_two_pow_sub_one,decide_eq_true hx] at head
      cases t : (h j).testBit x <;> simp_all

private theorem cover_ok (h : ℕ → ℕ) (hx : x < 2^b) (ds : List Candidate)
    (eq : (cover b h ds).testBit x = true) :
    ∃ d∈ds, ∀ j < b, (h j).testBit x = d.seed b j := by
  induction ds with
  | nil => simp [cover] at eq
  | cons d ds ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true] at eq
    rcases eq with good|rest
    · exact ⟨d,by simp,fun j hj => match_ok h hx _ good j (List.mem_range.mpr hj)⟩
    obtain ⟨e,mem,ok⟩ := ih rest
    exact ⟨e,List.mem_cons_of_mem d mem,ok⟩

def checks (a b : ℕ) (w : Word) (T : ℕ) (out : Catalogue) (n : ℕ)
    (ds : List Candidate) : Bool :=
  decide (0 < w.len ∧ w.len ∣ n) &&
  (cover b (planes a b w n) ds == full b) &&
  ds.all (fun d => d.fits a b w && out.any (fun y =>
    decide (y.1=d.out ∧ max T (b+1)+(w.len-1)+n ≤ y.2)))

theorem transfer {out : Catalogue} {n : ℕ} {ds : List Candidate}
    (pa : 0 < a) (ab : a ≤ b) (law : Law a b u v)
    (pat : Pattern u w T) (ok : checks a b w T out n ds = true) :
    InList v out := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨len,mul⟩,all⟩,valid⟩ := ok
  let base := max T (b+1)
  obtain ⟨j,hj,phase⟩ := (pat.later (le_max_left T (b+1))).align len
  have high : b < base+j := by unfold base; omega
  obtain ⟨x,hx,state⟩ := realize pa ab law high phase
  have bit : (cover b (planes a b w n) ds).testBit x = true := by
    rw [all,full,Nat.testBit_two_pow_sub_one,decide_eq_true hx]
  obtain ⟨e,he,hit⟩ := cover_ok _ hx _ bit
  obtain ⟨fits,y,mem,eq,le⟩ := valid e he
  refine ⟨y,mem,?_⟩
  rw [eq]
  apply Pattern.later (s:=y.2) (T:=base+j+n) _ (by unfold base;omega)
  apply follows (d:=e) (w:=w) pa ab law (by omega) _ _ fits
  · intro i
    rw [Nat.add_assoc,phase,Word.shift mul]
  intro i hi
  exact (state n i hi).symm.trans (hit i hi)

#print axioms transfer
end BCert.SharpGrid
