import PulseCount
import ThreePinsAligned
import DropKeys

/-! Join the first triangle, the arithmetic prescription, and the last
creation of a drop at the very same edge. -/
namespace BCert.Row12.Neighbors
open Falling Progression
variable {L : Set Pos} {n k r : ℕ}

/-- Site r has a 10 edge from some creation onward, with a preceding-row
witness in one of the two indicated columns. -/
def arrival (L : Set Pos) (k r : ℕ) : Prop :=
  ∃ j v, 1 ≤ j ∧ j < k/3-1 ∧ (v+1=r ∨ v=r) ∧ key L k j v ∧
    ¬edge (Travel.sample L k j) r ∧ ∀ b, j < b → edge (Travel.sample L k b) r

def passage (L : Set Pos) (k r : ℕ) : Prop :=
  ¬edge (Travel.sample L k 1) r ∧ retained L k (r-1) ∧ arrival L k r

theorem passage_of_keep (law : IsPSet L) (lo : 12 ≤ k) (hr : 1 ≤ r)
    (fit : r+1 < k) (init : Travel.sample L k 1 r → Travel.sample L k 1 (r+1))
    (late : retained L k (r-1)) : passage L k r := by
  have start : ¬ edge (Travel.sample L k 1) r := fun h => h.2 (init h.1)
  have stop (t : ℕ) (ht : k/3-1≤t) : edge (Travel.sample L k t) r := by
    have h := (late t ht).2
    rwa [show r-1+1=r by omega,show r-1+2=r+1 by omega] at h
  obtain ⟨j,v,hj,lt,vt,lb,pay,no,pre⟩ :=
    from_new law (by omega) le_rfl (by omega) hr fit (stop (k/3-1) le_rfl) start
  refine ⟨start,late,j,v,hj,lt,by omega,pay,no,fun b hb => ?_⟩
  rcases le_total b (k/3-1) with le|le
  · exact pre _ hb le
  exact stop _ le

/-- One new drop, paired with a different retained isolated one. -/
def pairedPassage (L : Set Pos) (k : ℕ) : Prop :=
  (passage L k 26 ∧ (retained L k 29 ∨ retained L k 33)) ∨
  (passage L k 30 ∧ (retained L k 21 ∨ retained L k 25))

theorem transit (law : IsPSet L) (a : Align n 35) (dry : Dry L n) :
    pairedPassage L (2*n+1) := by
  have tr := tracks law dry a
  have hi := tr.high
  obtain ⟨i,j⟩ := a.firstEdges law (by decide)
  rcases tr.pair law (show 21≤25 by decide) (by decide) (by decide) with h|h
  · exact .inl ⟨passage_of_keep law (by omega) (by decide) (by omega) i h,
      tr.pair law (show 21≤29 by decide) (by decide) (by decide)⟩
  exact .inr ⟨passage_of_keep law (by omega) (by decide) (by omega) j h,
    tr.pair law (show 21≤21 by decide) (by decide) (by decide)⟩

theorem alignedPassages (law : IsPSet L) (none : ¬ Family) :
    ∃ b M c : ℕ, 0 < M ∧ b.Coprime M ∧
      ∀ k, c < k → k ≡ b [MOD M] →
        k%12=11 ∧ pairedPassage L k := by
  obtain ⟨s,ready⟩ := line law none 35
  have odd : (2*s.a+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨2*s.a+1,2*s.m,2*s.a+1+2*s.cut,Nat.mul_pos (by decide) s.pos,
    Nat.Coprime.mul_right odd s.right,?_⟩
  intro k gt eq
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2*s.a+1 ≤ k)).mp eq.symm
  have shape : k=2*(s.a+s.m*j)+1 := by rw [hj];ring
  have mem : s.has (s.a+s.m*j) :=
    ⟨by omega,Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
  obtain ⟨a,dry⟩ := ready _ mem
  rw [shape]
  exact ⟨by have := a.six;omega,transit law a dry⟩

theorem primePassages (law : IsPSet L) (none : ¬ Family) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%12=11 ∧
      ∀ j : ℕ, let k := p^(d*j+1); pairedPassage L k := by
  obtain ⟨b,M,c,pos,unit,h⟩ := alignedPassages law none
  refine ⟨M.totient,Nat.totient_pos.mpr pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (c+u) pos.ne' unit
  have up : p.Coprime M := eq.gcd_eq.trans unit
  refine ⟨p,by omega,hp,(h p (by omega) eq).1,fun j => ?_⟩
  have pp : p≤p^(M.totient*j+1) := Nat.le_self_pow (by omega) _
  have e := ((Nat.ModEq.pow_totient up).pow j).mul_right p
  rw [← pow_mul,one_pow,one_mul,← pow_succ] at e
  exact (h _ (by omega) (e.trans eq)).2

theorem family_if_no_arrival (law : IsPSet L) (c : ℕ)
    (test : ∀ p, c < p → p.Prime → p%12=11 →
      ¬arrival L p 26 ∧ ¬arrival L p 30) : Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := primePassages law none
  obtain ⟨p,gt,hp,md,h⟩ := ps c
  have a := h 0
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at a
  exact a.elim (fun x => (test p gt hp md).1 x.1.2.2)
    (fun x => (test p gt hp md).2 x.1.2.2)

/-- A test on twelve ordinary bits from a single earlier sample. -/
def twoPeaks (w : Window.Word) : Prop :=
  (isolated w 25 ∧ (isolated w 29 ∨ isolated w 33)) ∨
  (isolated w 29 ∧ (isolated w 21 ∨ isolated w 25))

theorem pairedPassage.peaks (h : pairedPassage L k) {t : ℕ} (ht : k/3-1 ≤ t) :
    twoPeaks (Travel.sample L k t) := by
  rcases h with ⟨p,x⟩|⟨p,x⟩
  · exact .inl ⟨p.2.1 t ht,x.imp (fun a => a t ht) (fun b => b t ht)⟩
  exact .inr ⟨p.2.1 t ht,x.imp (fun a => a t ht) (fun b => b t ht)⟩

theorem family_if_few_peaks (law : IsPSet L) (c : ℕ)
    (test : ∀ p, c < p → p.Prime → p%12=11 →
      ¬twoPeaks (Travel.sample L p (p/3-1))) : Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := primePassages law none
  obtain ⟨p,gt,hp,md,h⟩ := ps c
  have a : pairedPassage L p := by simpa using h 0
  exact test p gt hp md (a.peaks le_rfl)

#print axioms pairedPassage.peaks
#print axioms family_if_few_peaks
#print axioms passage_of_keep
#print axioms transit
#print axioms alignedPassages
#print axioms primePassages
#print axioms family_if_no_arrival
end BCert.Row12.Neighbors
