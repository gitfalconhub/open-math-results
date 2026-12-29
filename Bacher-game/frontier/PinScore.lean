import PinChoice
import PathCover

/-! Quantitative dichotomy. Each failed outer test contributes
two different terminal drops. Lower variation therefore forces
specific good sets. If the inner test also fails, the band must
spend a separate preceding-row key. -/
namespace BCert.Row12.Falling
open Progression UnitRows Early BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {n k r u : ℕ}

open Finset BCert.Window
open BCert.Second.Gap (unit)
open scoped Classical
variable {s : Finset ℕ} {a m : ℕ}

noncomputable def outerWins (u : ℕ) (s : Finset ℕ) :=
  s.filter (four (2*u+1))

noncomputable def bothFail (u : ℕ) (s : Finset ℕ) :=
  s.filter (fun n => ¬four (2*u+1) n ∧ ¬Accept (2*n) (4*(2*u)))

/-- One distinct good fourth heap for each successful outer test. -/
theorem successes (h : ∀ n ∈ s, Packet u n) :
    ∃ f : {n // n ∈ outerWins u s} → ℕ, Function.Injective f ∧
      ∀ t, Accept (2*u+1) (f t) ∧ 4*(2*u+1)<f t := by
  have one (i : {n // n ∈ outerWins u s}) := (mem_filter.mp i.2).2
  let r := fun i => Classical.choose (one i)
  have z (i : {n // n ∈ outerWins u s}) := Classical.choose_spec (one i)
  have spec (i : {n // n ∈ outerWins u s}) :
      2*i.val-2 ≤ r i ∧ r i ≤ 2*i.val+1 ∧ Accept (2*u+1) (partnerHeap (2*u+1) (r i)) :=
    z i
  have x (i : {n // n ∈ outerWins u s}) := h i.val (mem_filter.mp i.2).1
  refine ⟨fun i => partnerHeap (2*u+1) (r i),?_,?_⟩
  · intro i j eq
    have li := (spec i).1
    have hi := (spec i).2.1
    have lj := (spec j).1
    have hj := (spec j).2.1
    have p := (x i).odd
    have q := (x j).odd
    have z1 := (x i).middle.2.1
    have z2 := (x j).middle.2.1
    have e := extra_distinct (show r i<2*u+1 by omega) (show r j<2*u+1 by omega) eq
    exact Subtype.ext (by omega)
  intro i
  refine ⟨(spec i).2.2,?_⟩
  have z := spot_big (r:=partner (2*u+1) (r i)) (by decide : 0<1) (by omega : 0<2*u+1)
  dsimp only [partnerHeap]
  omega

theorem drop_pairs (law : IsPSet L) (h : ∀ n ∈ s, Packet u n)
    (inside : ∀ n ∈ s, a ≤ 2*n-2 ∧ 2*n+1 ≤ a+m) (lost : ∀ n ∈ s, ¬four (2*u+1) n) :
    2*s.card ≤ (downs (Travel.sample L (2*u+1) (horizon (2*u+1))) a m).card := by
  have place (i : ↥s) (j : Fin 2) :
      2*i.val-2+2*j.val ∈ downs (Travel.sample L (2*u+1) (horizon (2*u+1))) a m := by
    have e := h i.1 i.2
    have b := inside i.1 i.2
    have t := e.size
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),e.stripe law (lost i.1 i.2) j.val j.isLt⟩
  let f : (↥s × Fin 2) → ↥(downs (Travel.sample L (2*u+1) (horizon (2*u+1))) a m) :=
    fun z => ⟨_,place z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨p,q⟩ eq
    have v : 2*i.val-2+2*j.val = 2*p.val-2+2*q.val := congrArg Subtype.val eq
    have e := (h i.val i.2).odd
    have d := (h p.val p.2).odd
    have z := (h i.val i.2).size
    have w := (h p.val p.2).size
    exact Prod.ext (Subtype.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective f inj

theorem packet_score (law : IsPSet L) (hu : 2≤u) (ha : 1≤a)
    (h : ∀ n ∈ s, Packet u n) (inside : ∀ n ∈ s, a ≤ 2*n-2 ∧ 2*n+1 ≤ a+m) :
    4*s.card ≤ Ends.edges (Ends.atHeap L (2*u+1)) a (a+m) + 1 +
      4*(outerWins u s).card := by
  have b := drop_pairs (s:=s.filter (fun n => ¬four (2*u+1) n)) law
    (fun n g => h n (mem_filter.mp g).1)
    (fun n g => inside n (mem_filter.mp g).1)
    (fun _ g => (mem_filter.mp g).2)
  have c := card_filter_add_card_filter_not (s:=s) (four (2*u+1))
  rw [Powers.actualCount law (by omega : 5 ≤ 2*u+1) ha]
  change _ ≤ changes (Travel.sample L (2*u+1) (horizon (2*u+1))) a m + _ + _
  have d := count_down (Travel.sample L (2*u+1) (horizon (2*u+1))) a m
  have e : unit (Travel.sample L (2*u+1) (horizon (2*u+1)) a) ≤ 1 := by
    unfold unit; split <;> omega
  unfold outerWins
  omega

theorem packet_budget (law : IsPSet L) (hu : 2≤u) (ha : 1≤a) (fit : a+m < 2*u+1)
    (h : ∀ n ∈ s, Packet u n) (inside : ∀ n ∈ s, a ≤ 2*n-2 ∧ 2*n+1 ≤ a+m)
    (t : ℕ) :
    4*s.card ≤ Cuts.best L (2*u+1) t a m + 1 + 4*(outerWins u s).card := by
  have z := packet_score law hu ha h inside
  have p := Cuts.physical_best law (by omega : 5≤2*u+1) ha fit t
  omega

theorem remaining_keys (law : IsPSet L) (h : ∀ n ∈ s, Packet u n) :
    charged L u (bothFail u s) := by
  have all (i : {n // n ∈ bothFail u s}) : ∃ b, placed L (2*u+1) (2*i.val-2) b := by
    obtain ⟨hs,no,p⟩ := mem_filter.mp i.2
    obtain ⟨b,j,_⟩ := (((h i.1 hs).alternative law).resolve_left no |>.resolve_left p).2
    exact ⟨b,j⟩
  let f := fun i => Classical.choose (all i)
  have q (i : {n // n ∈ bothFail u s}) : placed L (2*u+1) (2*i.val-2) (f i) :=
    Classical.choose_spec (all i)
  refine ⟨f,?_,fun i => ⟨q i,(q i).real⟩⟩
  intro i j eq
  have x := (h i.1 (mem_filter.mp i.2).1).odd
  have y := (h j.1 (mem_filter.mp j.2).1).odd
  have p := (h i.1 (mem_filter.mp i.2).1).size
  have e := (h j.1 (mem_filter.mp j.2).1).size
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact ((q i).separated (q j) (by omega) eq).elim
  · exact Subtype.ext a
  exact ((q j).separated (q i) (by omega) eq.symm).elim

#print axioms remaining_keys
#print axioms successes
#print axioms drop_pairs
#print axioms packet_score
#print axioms packet_budget
end BCert.Row12.Falling
