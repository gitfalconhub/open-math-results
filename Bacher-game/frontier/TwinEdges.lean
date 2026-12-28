import TwinMarks

/-! The two end tests use consecutive sites in the original rows. -/
namespace BCert.Row12.Ends
open Finset Progression
open scoped Classical
variable {L : Set Pos} {k n b : ℕ}

noncomputable def edges (v : ℕ → Prop) (start stop : ℕ) : ℕ :=
  ((Ico start stop).filter fun t => ¬ (v t ↔ v (t+1))).card

/-- Count changes in the two end segments. The second is read backwards. -/
noncomputable def total (L : Set Pos) (k n : ℕ) : ℕ :=
  edges (Probe L 1 k) 2 n +
  edges (fun r => Probe L 1 (k+2) (k+2-r)) 1 n

theorem Twin.full (h : Twin L k n) :
    total L k n = (n-2)+(n-1) := by
  have a : edges (Probe L 1 k) 2 n = n-2 := by
    unfold edges
    rw [filter_true_of_mem, Nat.card_Ico]
    intro r hr
    have g := mem_Ico.mp hr
    rw [h.1 r g.1 g.2.le,h.1 (r+1) (by omega) (by omega)]
    omega
  have b' : edges (fun r => Probe L 1 (k+2) (k+2-r)) 1 n = n-1 := by
    unfold edges
    rw [filter_true_of_mem, Nat.card_Ico]
    intro r hr
    have g := mem_Ico.mp hr
    change ¬ (Probe L 1 (k+2) (k+2-r) ↔ Probe L 1 (k+2) (k+2-(r+1)))
    rw [h.2 r g.1 g.2.le,h.2 (r+1) (by omega) (by omega)]
    omega
  rw [total,a,b']

theorem full_progression (law : IsPSet L) (none : ¬Family) (n b : ℕ) :
    ∃ s : Course, ∀ k, s.has k →
      n+b+6<k ∧ Aligned k n ∧ total L k n = (n-2)+(n-1) := by
  obtain ⟨s,ok⟩ := twins law none n b
  refine ⟨s,fun k hk => ?_⟩
  obtain ⟨gt,a,h⟩ := ok k hk
  exact ⟨gt,a,h.full⟩

theorem family_of_one_repeat (law : IsPSet L) (n b : ℕ)
    (test : ∀ s : Course, (∀ k, s.has k → n+b+6<k ∧ Aligned k n) →
      ∃ k, s.has k ∧ total L k n < (n-2)+(n-1)) : Family := by
  apply family_of_breaks law n b
  intro s ok
  obtain ⟨k,hk,lt⟩ := test s ok
  exact ⟨k,hk,fun h => (ne_of_lt lt) h.full⟩

theorem family_of_bound (law : IsPSet L) (n b : ℕ)
    (test : ∀ k, b<k → k%2=1 → Aligned k n → total L k n < (n-2)+(n-1)) :
    Family := by
  apply family_of_one_repeat law n b
  intro s ok
  obtain ⟨k,gt,hk⟩ := s.above b
  exact ⟨k,hk,test k gt (Course.odd hk) (ok k hk).2⟩

/-- The same test in the original four-pile outcomes at the earlier
    observation times. -/
def atHeap (L : Set Pos) (k r : ℕ) := P L (4*k) (4*(2*k*Early.horizon k+r))

def BadFive (L : Set Pos) (k : ℕ) :=
  atHeap L k 2 ∧ ¬ atHeap L k 3 ∧
  atHeap L (k+2) (k+1) ∧ ¬ atHeap L (k+2) k ∧ atHeap L (k+2) (k-1)

theorem Twin.five (law : IsPSet L) (hk : 5 ≤ k) (n3 : 3 ≤ n) (h : Twin L k n) :
    BadFive L k := by
  have a := (h.1 2 (by decide) (by omega)).mpr (by decide)
  have x := h.1 3 (by decide) n3
  have p := (h.2 1 (by decide) (by omega)).mpr (by decide)
  have q := h.2 2 (by decide) (by omega)
  have r := (h.2 3 (by decide) n3).mpr (by decide)
  rw [show k+2-1=k+1 by omega] at p
  rw [show k+2-2=k by omega] at q
  rw [show k+2-3=k-1 by omega] at r
  have fast (u v : ℕ) (hu : 5≤u) (hv : 1≤v) :
      atHeap L u v ↔ Probe L 1 u v := Early.fast_probe law hu hv
  exact ⟨(fast _ _ hk (by decide)).mpr a,
    fun b => (by decide : ¬(3:ℕ)%2=0) (x.mp ((fast _ _ hk (by decide)).mp b)),
    (fast _ _ (by omega) (by omega)).mpr p,
    fun b => (by decide : ¬(2:ℕ)%2=1) (q.mp ((fast _ _ (by omega) (by omega)).mp b)),
    (fast _ _ (by omega) (by omega)).mpr r⟩

theorem five_progression (law : IsPSet L) (none : ¬Family) (b : ℕ) :
    ∃ s : Course, ∀ k, s.has k → b<k ∧ 120 ∣ k+1 ∧ BadFive L k := by
  obtain ⟨s,sub,h⟩ := both law none (start 3 b)
  refine ⟨s,fun k hk => ?_⟩
  have big : 3+b+6<k := (sub k hk).1
  have e : k ≡ 239 [MOD 240] := (sub k hk).2
  have f := e.add_right 1
  have dy : 240 ∣ k+1 := Nat.modEq_zero_iff_dvd.mp f
  have dv : 120 ∣ k+1 := dvd_trans (by decide : 120 ∣ 240) dy
  have a := align (sub k hk)
  obtain ⟨l,r⟩ := h k hk
  have o := Course.odd hk
  have cop (z : ℕ) (zr : z≤3) : z+2 ∣ k+1 :=
    dvd_trans (dvd_mul_left _ _) (a (z+2) (by omega) (by omega))
  have t : Twin L k 3 := ⟨
    fun z p q => atLeft law o l p (by omega) (a _ (by omega) (by omega)) (cop z q),
    fun z p q => atRight law o r p (by omega) (a _ (by omega) (by omega)) (cop z q)⟩
  exact ⟨by omega,dv,t.five law (by omega) (by decide)⟩

/-- In particular an eventual exclusion of a five-position pattern,
    only on k = -1 modulo 120, would suffice. -/
theorem family_of_five (law : IsPSet L) (b : ℕ)
    (excl : ∀ k, b<k → 120 ∣ k+1 → ¬ BadFive L k) : Family := by
  by_contra none
  obtain ⟨s,h⟩ := five_progression law none b
  obtain ⟨k,_,hk⟩ := s.above b
  obtain ⟨gt,dv,p⟩ := h k hk
  exact excl k gt dv p

#print axioms Twin.five
#print axioms five_progression
#print axioms family_of_five
#print axioms Twin.full
#print axioms full_progression
#print axioms family_of_one_repeat
#print axioms family_of_bound
end BCert.Row12.Ends
