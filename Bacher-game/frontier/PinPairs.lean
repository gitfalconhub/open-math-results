import PinScore

/-! Count a separate outer heap for each failed two-bit target in
each packet. Counting the successes individually doubles the
coefficient of the variation deficit available as a lower bound. -/
namespace BCert.Row12.Falling
open Progression UnitRows Early BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {n k r u : ℕ}

open Finset BCert.Window
open BCert.Second.Gap (unit)
open scoped Classical
variable {s : Finset ℕ} {a m : ℕ}

abbrev PairIndex (s : Finset ℕ) := ↥s × Fin 2
def headSite (i : PairIndex s) := 2*i.1.val-2+2*i.2.val
def priceHeap (u : ℕ) (i : PairIndex s) (j : Fin 2) :=
  partnerHeap (2*u+1) (headSite i+j.val)

noncomputable def validPairs (u : ℕ) (s : Finset ℕ) :=
  (univ : Finset (PairIndex s)).filter (fun i => ∃ j, Accept (2*u+1) (priceHeap u i j))

theorem check_site (p : ∀ n ∈ s, Packet u n) (i : PairIndex s) (j : Fin 2) :
    evenMark (2*u+1) (headSite i+j.val) := by
  rw [headSite,Nat.add_assoc]
  exact (p i.1.val i.1.2).outside _ (by omega)

theorem distinct_candidate (p : ∀ n ∈ s, Packet u n) {i z : PairIndex s} {j w : Fin 2}
    (eq : priceHeap u i j = priceHeap u z w) : i=z ∧ j=w := by
  have h := extra_distinct (check_site p i j).2.1 (check_site p z w).2.1 eq
  have x := p i.1.val i.1.2
  have y := p z.1.val z.1.2
  have e := x.odd
  have d := y.odd
  have lo := x.size
  have hi := y.size
  unfold headSite at h
  exact ⟨Prod.ext (Subtype.ext (by omega)) (Fin.ext (by omega)),Fin.ext (by omega)⟩

theorem outer_family (p : ∀ n ∈ s, Packet u n) :
    ∃ f : ↥(validPairs u s) → ℕ, Function.Injective f ∧
      ∀ i, Accept (2*u+1) (f i) ∧ 4*(2*u+1)<f i := by
  have win (i : ↥(validPairs u s)) := (mem_filter.mp i.2).2
  let j := fun i => Classical.choose (win i)
  refine ⟨fun i => priceHeap u i.val (j i), ?_,?_⟩
  · intro i z eq
    exact Subtype.ext (distinct_candidate p eq).1
  intro i
  refine ⟨Classical.choose_spec (win i),?_⟩
  have e := spot_big (r:=partner (2*u+1) (headSite i.val+(j i).val))
    (by decide : 0<1) (by omega : 0<2*u+1)
  dsimp only [priceHeap,partnerHeap]
  omega

theorem no_success (law : IsPSet L) (p : ∀ n ∈ s, Packet u n)
    (hu : 2≤u) (i : PairIndex s) (miss : ¬∃ j, Accept (2*u+1) (priceHeap u i j)) :
    edge (Travel.sample L (2*u+1) (horizon (2*u+1))) (headSite i) := by
  have term (j : Fin 2) :
      Travel.sample L (2*u+1) (horizon (2*u+1)) (headSite i+j.val) ↔
        (headSite i+j.val)%2=0 := by
    have q := check_site p i j
    rw [quick law (by omega) q.1]
    by_contra ne
    exact miss ⟨j,(partner_test law (by omega) (q.read law (by omega))).mpr ne⟩
  have h : headSite i % 2 = 0 := by unfold headSite;omega
  exact ⟨(term 0).mpr h,fun x => by
    have z : (headSite i+1)%2=0 := (term 1).mp x
    omega⟩

theorem per_pair (law : IsPSet L) (hu : 2≤u) (ha : 1≤a)
    (p : ∀ n ∈ s, Packet u n) (inside : ∀ n ∈ s, a ≤ 2*n-2 ∧ 2*n+1 ≤ a+m) :
    4*s.card ≤ Ends.edges (Ends.atHeap L (2*u+1)) a (a+m) + 1 +
      2*(validPairs u s).card := by
  let lost := (univ : Finset (PairIndex s)).filter
    (fun i => ¬∃ j, Accept (2*u+1) (priceHeap u i j))
  let v := Travel.sample L (2*u+1) (horizon (2*u+1))
  have dm (i : ↥lost) : headSite i.val ∈ downs v a m := by
    have h := inside i.val.1.val i.val.1.2
    have x := (p i.val.1.val i.val.1.2).size
    exact mem_filter.mpr ⟨mem_Ico.mpr (by unfold headSite;omega),
      no_success law p hu i.val (mem_filter.mp i.2).2⟩
  let f : ↥lost → ↥(downs v a m) := fun i => ⟨_,dm i⟩
  have inj : Function.Injective f := by
    intro i z eq
    have g : headSite i.val = headSite z.val := congrArg Subtype.val eq
    have q : priceHeap u i.val 0 = priceHeap u z.val 0 := by rw [priceHeap,priceHeap,g]
    exact Subtype.ext (distinct_candidate p q).1
  have num : lost.card ≤ (downs v a m).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have c : (validPairs u s).card + lost.card = 2*s.card := by
    unfold validPairs lost
    rw [card_filter_add_card_filter_not]
    simp [PairIndex,Nat.mul_comm]
  rw [Powers.actualCount law (by omega : 5 ≤ 2*u+1) ha]
  change _ ≤ changes v a m + 1 + _
  have d := count_down v a m
  have e : unit (v a) ≤ 1 := by unfold unit;split <;> omega
  omega

#print axioms distinct_candidate
#print axioms outer_family
#print axioms no_success
#print axioms per_pair
end BCert.Row12.Falling
