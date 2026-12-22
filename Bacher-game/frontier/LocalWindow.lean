import PackedBits

/- Separate periods for each core avoid a simultaneous common period
   for the whole closure under internal moves. Each expanded string is
   checked against its own periodic description before use. -/
namespace BCert.LocalWindow

def fill (r : Row) (n : ℕ) : ℕ :=
  let a := r.stop
  let p := r.period
  let low := r.bits &&& (2^a-1)
  let term := (r.bits >>> a) &&& (2^p-1)
  let count := n/p+1
  low ||| ((term * ((2^(p*count)-1)/(2^p-1))) <<< a)

def represents (r : Row) (n z : ℕ) : Bool :=
  let base := 2^(r.stop+r.period)-1
  decide (0 < r.period) &&
  (((r.bits ^^^ z) &&& base) == 0) &&
  (((z ^^^ (z <<< r.period)) &&& ((2^(n+1)-1) ^^^ base)) == 0 ||
    decide (n+1 < r.stop+r.period))

def packed (b : Book) (n : ℕ) : Packed.Read := fun c =>
  match b[c]? with
  | none => none
  | some r =>
    let w := fill r n
    if represents r n w then some w else none

def limit (h : ℕ) (r : Row) := r.stop+h+r.stride

def rowCheck (old b : Book) (h : ℕ) (c : List ℕ) (r : Row) : Bool :=
  let n := limit h r
  decide (r.lo=1 ∧ 0 < r.stop ∧ 0 < r.period ∧ 0 < r.stride ∧ r.period ∣ r.stride) &&
  (c.all fun i => decide (0 < i ∧ i ≤ h)) &&
  ((edges c).all (ready b (r.stop+h) r.stride)) &&
  ((List.range' 1 h).all fun i => peek old (i::c) == some (r.bit i)) &&
  match packed b n c with
  | none => false
  | some z => Packed.high (packed b n) c h n z

def check (old b : Book) (h : ℕ) : Bool :=
  b.toList.all (fun e => rowCheck old b h e.1 e.2)

variable {r : Row} {n z x h B : ℕ} {b old : Book} {c : List ℕ}
  {v : Bool} {L : Set Pos}

theorem decoded (ok : represents r n z=true) (le : x ≤ n) :
    z.testBit x = r.bit x := by
  simp only [represents,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨p,small⟩,large⟩ := ok
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases lo : x < r.stop+r.period
    · have bit := congrArg (fun t : ℕ => t.testBit x) small
      simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
        decide_eq_true lo,Bool.and_true,Nat.zero_testBit] at bit
      have same : z.testBit x = r.bits.testBit x := by
        cases a : z.testBit x <;> cases b : r.bits.testBit x <;> simp_all
      rw [same,Row.bit]
      split
      · rfl
      rw [Nat.mod_eq_of_lt (show x-r.stop < r.period by omega),Nat.add_sub_of_le (by omega)]
    have m := large.resolve_right (by omega)
    have bit := congrArg (fun t : ℕ => t.testBit x) m
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft,decide_eq_true (show x≥r.period by omega),Bool.true_and,
      decide_eq_true (show x<n+1 by omega),decide_eq_false lo,Nat.zero_testBit] at bit
    have same : z.testBit x = z.testBit (x-r.period) := by
      cases a : z.testBit x <;> cases b : z.testBit (x-r.period) <;> simp_all
    rw [same,ih _ (by omega) (by omega)]
    have sh := shiftBit r (x:=x-r.period) (by omega) (dvd_refl r.period)
    rw [Nat.sub_add_cancel (by omega)] at sh
    exact sh.symm

private theorem packed_info (got : packed b n c = some z) :
    ∃ r, b[c]? = some r ∧ represents r n z=true := by
  unfold packed at got
  cases br : b[c]? with
  | none => simp [br] at got
  | some u =>
    simp only [br] at got
    split at got
    · rename_i ok
      exact ⟨u,rfl,by rwa [←Option.some.inj got]⟩
    contradiction

theorem lifted (ok : check old b h=true) {e : Edge}
    (got : Packed.sample (packed b n) x e = some v)
    (pos : e.2 < x) (le : x ≤ n) : sample b x e = some v := by
  unfold Packed.sample at got
  cases f : packed b n e.1 with
  | none => simp [f] at got
  | some w =>
    simp only [f,Option.map_some,Option.some.injEq] at got
    obtain ⟨t,k,m⟩ := packed_info f
    have valid := List.all_eq_true.mp ok (e.1,t)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr k)
    change rowCheck old b h e.1 t=true at valid
    simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at valid
    have base := valid.1.1.1.1
    rw [decoded m (by omega)] at got
    unfold sample readAt
    rw [k]
    simp only [if_pos (show t.lo ≤ x-e.2 ∧ (x-e.2<t.stop ∨ 0<t.period) by omega),got]

theorem equation (ok : check old b h=true) (br : b[c]?=some r)
    (lo : h < x) (hi : x ≤ limit h r) :
    verifies (r.bit x) (edges c) (sample b x) = true := by
  have g := List.all_eq_true.mp ok (c,r) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr br)
  change rowCheck old b h c r = true at g
  simp only [rowCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨_,bd⟩,_⟩,_⟩,pack⟩ := g
  cases e : packed b (limit h r) c with
  | none => simp [e] at pack
  | some w =>
    rw [e] at pack
    obtain ⟨t,m,rep⟩ := packed_info e
    rw [br] at m
    cases m
    have test := Packed.high_ok pack (fun a u => (bd a u).2) lo hi
    rw [decoded rep hi] at test
    have less (e : Edge) (he : e ∈ edges c) : e.2 < x := by
      simp only [edges,List.mem_append,List.mem_map] at he
      rcases he with ⟨_,_,rfl⟩|⟨i,u,rfl⟩
      · exact lt_of_le_of_lt (Nat.zero_le _) lo
      exact lt_of_le_of_lt (bd _ u).2 lo
    cases eq : r.bit x <;> simp only [eq,verifies,Bool.false_eq_true,if_false,
      if_true,List.any_eq_true,List.all_eq_true,beq_iff_eq] at test ⊢
    · obtain ⟨e,he,z⟩ := test
      exact ⟨e,he,lifted ok z (less e he) hi⟩
    exact fun e he => lifted ok (test e he) (less e he) hi

theorem correct (law : IsPSet L) (hb : valid old B=true) (ok : check old b h=true)
    (s : Pos) : ∀ (x : ℕ) (c : List ℕ) (v : Bool), (↑(x::c) : Pos)=s →
      readAt b c x=some v → (s ∈ L ↔ v=true) := by
  induction s using WellFounded.induction (measure (fun t : Pos => t.sum)).wf with
  | h s ih =>
    rintro x c v rfl hit
    unfold readAt at hit
    cases br : b[c]? with
    | none => simp [br] at hit
    | some r =>
      have g := List.all_eq_true.mp ok (c,r) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr br)
      change rowCheck old b h c r=true at g
      simp only [rowCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at g
      obtain ⟨⟨⟨⟨⟨l,pos,per,stride,dv⟩,bd⟩,edgesOK⟩,start⟩,_⟩ := g
      simp only [br,per,or_true,and_true,l] at hit
      split at hit
      · rename_i px
        have eq : r.bit x = v := Option.some.inj hit
        subst v
        by_cases small : x ≤ h
        · exact peek_sound law hb (start x (memRange (by omega) (by omega)))
        have all : top b c r (r.stop+h)=true := by
          simp only [top,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
          refine ⟨⟨⟨⟨stride,by omega,dv⟩,fun i hi => ?_⟩,edgesOK⟩,?_⟩
          · have := bd i hi;omega
          intro i hi
          rw [List.mem_range'] at hi
          obtain ⟨u,lt,rfl⟩ := hi
          apply equation ok br (by omega)
          unfold limit;omega
        have rule : verifies (r.bit x) (edges c) (sample b x)=true := by
          by_cases hi : r.stop+h ≤ x
          · exact topAll all x hi
          apply equation ok br (by omega)
          unfold limit;omega
        have moves := edge_iff x c (fun i m => (bd _ m).1)
          (fun i m => lt_of_le_of_lt (bd _ m).2 (by omega)) (by omega)
        apply step law (edges c) (target x) (sample b x) moves rule
        intro e he u hu
        exact ih _ (decreases ((moves _).mpr ⟨_,he,rfl⟩)) _ _ _ rfl hu
      contradiction

#print axioms decoded
#print axioms correct
end BCert.LocalWindow
