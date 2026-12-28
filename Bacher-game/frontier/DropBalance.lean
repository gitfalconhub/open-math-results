import LiftDrop
import PartnerVariation

/-!
Moving drops by at most one site is injective, so the gains and losses
can be counted exactly over the true finite window. The boundary target
one site beyond the window will be accounted for separately.
-/
namespace BCert.Row12.Travel
open Finset
open scoped Classical

variable {L : Set Pos} {k n r s : ℕ}

/-- At even quotient number 2n, sample row 2k at the even offset 2r. -/
def slot (k n r : ℕ) := 2*k*(2*n) + 2*r

def sample (L : Set Pos) (k n r : ℕ) : Prop :=
  E L (2*k) (slot k n r)

noncomputable def falls (L : Set Pos) (k n : ℕ) : Finset ℕ :=
  (Ico 2 k).filter fun r => Fall L (2*k) (slot k n r)

theorem mem_falls : r ∈ falls L k n ↔
    2 ≤ r ∧ r < k ∧ sample L k n (r-1) ∧ ¬sample L k n r := by
  rw [falls,mem_filter,mem_Ico]
  simp only [Fall,sample,slot]
  by_cases h : 2 ≤ r
  · rw [show 2*k*(2*n)+2*r-2=2*k*(2*n)+2*(r-1) by omega]
    tauto
  simp [h]

theorem separate (hr : r ∈ falls L k n) (hs : s ∈ falls L k n) (lt : r<s) :
    r+1<s := by
  by_contra miss
  have e : s-1=r := by omega
  exact (mem_falls.mp hr).2.2.2 (e ▸ (mem_falls.mp hs).2.2.1 : sample L k n r)

/-- An old target, including the possible boundary position k.
When neither target is a drop we leave the site in place. -/
noncomputable def target (L : Set Pos) (k n r : ℕ) : ℕ :=
  if Fall L (2*k) (slot k n r) then r
  else if Fall L (2*k) (slot k n (r+1)) then r+1 else r

theorem bounds : r ≤ target L k n r ∧ target L k n r ≤ r+1 := by
  unfold target
  split_ifs <;> omega

theorem target_inj : Set.InjOn (target L k n) ↑(falls L k (n+1)) := by
  intro r hr s hs eq
  have a := bounds (L:=L) (k:=k) (n:=n) (r:=r)
  have b := bounds (L:=L) (k:=k) (n:=n) (r:=s)
  change r ∈ falls L k (n+1) at hr
  change s ∈ falls L k (n+1) at hs
  rcases lt_trichotomy r s with l|e|g
  · have := separate hr hs l
    omega
  · exact e
  · have := separate hs hr g
    omega

noncomputable def matched (L : Set Pos) (k n : ℕ) : Finset ℕ :=
  (falls L k (n+1)).filter fun r => target L k n r ∈ falls L k n

noncomputable def fresh (L : Set Pos) (k n : ℕ) : Finset ℕ :=
  falls L k (n+1) \ matched L k n

noncomputable def lost (L : Set Pos) (k n : ℕ) : Finset ℕ :=
  falls L k n \ (matched L k n).image (target L k n)

theorem balance : (falls L k (n+1)).card + (lost L k n).card =
    (falls L k n).card + (fresh L k n).card := by
  have a : matched L k n ⊆ falls L k (n+1) := filter_subset _ _
  have b : (matched L k n).image (target L k n) ⊆ falls L k n := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp hs).2
  have c : Set.InjOn (target L k n) ↑(matched L k n) :=
    fun _ hp _ hq eq => target_inj (a hp) (a hq) eq
  have u := card_sdiff_add_card_eq_card a
  have v := card_sdiff_add_card_eq_card b
  rw [card_image_of_injOn c] at v
  unfold fresh lost
  omega

theorem account :
    (falls L k (n+1)).card + (∑ t ∈ range n, (lost L k (t+1)).card) =
    (falls L k 1).card + (∑ t ∈ range n, (fresh L k (t+1)).card) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    have h := balance (L:=L) (k:=k) (n:=n+1)
    omega

theorem causes (law : IsPSet L) (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hr : r ∈ fresh L k n) :
    (r+1=k ∧ Fall L (2*k) (slot k n k)) ∨ Charge L (2*k) (slot k (n+1) r) := by
  obtain ⟨cur,old⟩ := mem_sdiff.mp hr
  obtain ⟨⟨l,u⟩,h⟩ := (show (2 ≤ r ∧ r<k) ∧ Fall L (2*k) (slot k (n+1) r) by
    simpa only [falls,mem_filter,mem_Ico] using cur)
  have jb : 4*(2*k) ≤ slot k (n+1) r := by
    have g := Nat.mul_le_mul_left (2*k) (show 4 ≤ 2*(n+1) by omega)
    unfold slot
    omega
  have q : ((slot k (n+1) r-1)/(2*k))%2=0 := by
    unfold slot
    rw [show 2*k*(2*(n+1))+2*r-1=2*k*(2*(n+1))+(2*r-1) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  have notUsed : target L k n r ∉ falls L k n := fun h' =>
    old (mem_filter.mpr ⟨cur,h'⟩)
  have no : ¬Fall L (2*k) (slot k n r) := by
    intro h'
    rw [target,if_pos h'] at notUsed
    exact notUsed (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,u⟩,h'⟩)
  have j1 : slot k (n+1) r - 2*(2*k) = slot k n r := by
    unfold slot
    rw [Nat.mul_succ, Nat.mul_add (2*k)]
    omega
  have j2 : slot k n r+2 = slot k n (r+1) := by unfold slot; omega
  have lift := fallOrCharge law (by omega) jb q h
  rw [j1,j2] at lift
  rcases lift.resolve_left no with h' | hc
  · rw [target,if_neg no,if_pos h'] at notUsed
    have ek : r+1=k := by
      by_contra e
      exact notUsed (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h'⟩)
    exact Or.inl ⟨ek,by rwa [ek] at h'⟩
  exact Or.inr hc

#print axioms target_inj
#print axioms balance
#print axioms account
#print axioms causes
end BCert.Row12.Travel


/-!
This is an identity for the same changes in the same game row as
PartnerVariation. The final term accounts for the two end values.
-/
namespace BCert.Row12.Travel
open Finset UnitRows UnitRows.Variation Progression
open scoped Classical

variable {L : Set Pos} {k n r : ℕ}

noncomputable def one (b : Prop) : ℕ := if b then 1 else 0

private theorem edge (a b : Prop) :
    cost (bit a) (bit b) + one a = 2 * one (a ∧ ¬b) + one b := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb,cost,bit,one]

private theorem walkFormula (u : ℕ → Prop) (a m : ℕ) :
    walk (bit (u a)) ((List.range' (a+1) m).map fun t => bit (u t)) + one (u a) =
    2 * (∑ t ∈ range m, one (u (a+t) ∧ ¬u (a+1+t))) + one (u (a+m)) := by
  induction m generalizing a with
  | zero => simp [walk]
  | succ m ih =>
    rw [List.range'_succ,List.map_cons,walk,sum_range_succ']
    have h := ih (a+1)
    have e := edge (u a) (u (a+1))
    have shift : (∑ t ∈ range m, one (u (a+(t+1)) ∧ ¬u (a+1+(t+1)))) =
        ∑ t ∈ range m, one (u (a+1+t) ∧ ¬u (a+1+1+t)) := by
      refine sum_congr rfl fun t _ => ?_
      rw [show a+(t+1)=a+1+t by omega,show a+1+(t+1)=a+1+1+t by omega]
    rw [shift,show a+m.succ=a+1+m by omega]
    simp only [Nat.add_zero]
    omega

theorem sample_final (L : Set Pos) (k r : ℕ) :
    sample L k (k+1) r ↔ Probe L 1 k r := by
  unfold sample E P slot Probe
  rw [show 2*(2*k*(2*(k+1))+2*r)=4*(1*(r+2*k*(1*k+1))) by ring,
    show 2*(2*k)=4*(1*k) by ring]

theorem terminal (hk : 2 ≤ k) :
    actual L k + one (Probe L 1 k 1) =
    2 * (falls L k (k+1)).card + one (Probe L 1 k (k-1)) := by
  have q := walkFormula (Probe L 1 k) 1 (k-2)
  have h : (falls L k (k+1)).card =
      ∑ t ∈ range (k-2), one (Probe L 1 k (1+t) ∧ ¬Probe L 1 k (1+1+t)) := by
    rw [falls,card_filter,range_eq_Ico]
    let f := fun t => one (Probe L 1 k (t-1) ∧ ¬Probe L 1 k t)
    have a := sum_Ico_add f 0 (k-2) 2
    rw [show k-2+2=k by omega,zero_add] at a
    have d : (∑ t ∈ Ico 0 (k-2), one (Probe L 1 k (1+t) ∧ ¬Probe L 1 k (1+1+t))) =
        ∑ t ∈ Ico 0 (k-2), f (2+t) := by
      refine sum_congr rfl fun t _ => ?_
      dsimp [f]
      rw [show 2+t-1=1+t by omega]
    rw [d,a]
    refine sum_congr rfl fun t ht => ?_
    have lo := (mem_Ico.mp ht).1
    have p : Fall L (2*k) (slot k (k+1) t) ↔ Probe L 1 k (t-1) ∧ ¬Probe L 1 k t := by
      rw [← sample_final,← sample_final,Fall,sample,sample]
      rw [show slot k (k+1) t-2=slot k (k+1) (t-1) by unfold slot; omega]
    exact congrArg one (propext p)
  unfold actual sites
  rw [show k-1=k-2+1 by omega,List.range'_succ,List.map_cons,first,h]
  rw [show 1+(k-2)=k-2+1 by omega] at q
  exact q

theorem gameBalance (hk : 2 ≤ k) :
    actual L k + one (Probe L 1 k 1) + 2*(∑ t ∈ range k, (lost L k (t+1)).card) =
    2*(falls L k 1).card + 2*(∑ t ∈ range k, (fresh L k (t+1)).card) +
    one (Probe L 1 k (k-1)) := by
  have a := account (L:=L) (k:=k) (n:=k)
  have b := terminal (L:=L) hk
  omega

#print axioms sample_final
#print axioms terminal
#print axioms gameBalance
end BCert.Row12.Travel
