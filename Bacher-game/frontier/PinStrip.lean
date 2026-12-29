import PinGrid
import PinScore

/-! A test stripe of width D*m. Every sub-stripe containing h
complete bands has at least 4*h-1 actual changes. -/
namespace BCert.Row12.Falling.Grid
open Early Progression UnitRows
open BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {a b d n r k M R D m i : ℕ}

theorem mark_of_divisor (pr : 2≤r) (rk : r<k) (a : 2*r ∣ k+1) :
    evenMark k r := by
  have u : (k+1).Coprime k := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have l := Nat.Coprime.of_dvd_left (dvd_trans (dvd_mul_left _ _) a) u
  obtain ⟨q,hq⟩ := a
  have eq : 2*q*r=k+1 := by rw [hq];ring
  have lo := Nat.mul_le_mul_left (2*q) pr
  have pm : 0<2*q := by
    by_contra h
    rw [show 2*q=0 by omega,Nat.zero_mul] at eq
    omega
  refine ⟨by omega,rk,l,2*q,by omega,pm,by omega,?_⟩
  rw [eq]
  change (k+1)%k=1%k
  rw [Nat.add_mod_left]

def stripe (L : Set Pos) (k R D m : ℕ) :=
  ∀ i, i < m → repeated (Travel.sample L k (horizon k)) (site R D i) 2

theorem obtain_stripe (law : IsPSet L) (g : PinGrid L R D)
    (odd : k%2=1) (miss : ¬Hit L 1 k) (big : (2*site R D m+20)^2 ≤ 2*(k+1))
    (al : ∀ i, i < m → ∀ t, t<4 → 2*(site R D i+t) ∣ k+1) :
    stripe L k R D m ∧ indexed L k R D m := by
  have room : 2*site R D m + 20 ≤ 2*(k+1) :=
    le_trans (Nat.le_self_pow (by decide : (2:ℕ)≠0) _) big
  have bars : stripe L k R D m := by
    intro i hi
    have sep := g.sep hi
    have lo : 2 ≤ site R D i := le_trans g.start (Nat.le_add_right _ _)
    have ev := g.even i
    have bit (z : ℕ) (hz : z<4) :
        Travel.sample L k (horizon k) (site R D i+z) ↔ (site R D i+z)%2=0 := by
      have w := mark_of_divisor (by omega) (by omega) (al i hi z hz)
      exact (quick law (by omega) w.1).trans
        (prescribed_at law odd miss (w.read law odd))
    intro j hj
    refine ⟨(bit (2*j) (by omega)).mpr (by omega),?_⟩
    rw [Nat.add_assoc]
    intro z
    have := (bit (2*j+1) (by omega)).mp z
    omega
  refine ⟨bars,?_⟩
  have one (i : Fin m) : ∃ b, placed L k (site R D i) b := by
    have h := g.sep i.isLt
    have lo : 2 ≤ site R D i := le_trans g.start (Nat.le_add_right _ _)
    apply pin_band law lo _ (al _ i.isLt 2 (by decide)) (g.high i) (bars i i.isLt)
    refine le_trans ?_ big
    rw [sq,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  let f (i : Fin m) := Classical.choose (one i)
  have atSite (i : Fin m) : placed L k (site R D i) (f i) := Classical.choose_spec (one i)
  refine ⟨f,?_,fun i => ⟨atSite i,(atSite i).real⟩⟩
  intro i j eq
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact ((atSite i).separated (atSite j) (g.sep a) eq).elim
  · exact Fin.ext a
  exact ((atSite j).separated (atSite i) (g.sep a) eq.symm).elim

open Finset BCert.Window
open scoped Classical

theorem local_load (law : IsPSet L) (g : PinGrid L R D) (hk : 5≤k)
    (s : stripe L k R D m) (span : a+b ≤ m) :
    4*b ≤ Ends.edges (Ends.atHeap L k) (site R D a) (site R D (a+b)) + 1 := by
  let v := Travel.sample L k (horizon k)
  have top : site R D (a+b) = site R D a + D*b := by unfold site;ring
  have ok (i : Fin b) (j : Fin 2) :
      site R D (a+i.val)+2*j.val ∈ downs v (site R D a) (D*b) := by
    have lo : site R D a ≤ site R D (a+i.val) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have hi := g.sep (show a+i.val<a+b by omega)
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),s _ (by omega : a+i.val < m) _ j.isLt⟩
  let f : Fin b × Fin 2 → ↥(downs v (site R D a) (D*b)) := fun z => ⟨_,ok z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨p,q⟩ eq
    have z : site R D (a+i.val)+2*j.val = site R D (a+p.val)+2*q.val :=
      congrArg Subtype.val eq
    rcases lt_trichotomy (a+i.val) (a+p.val) with l|l|l
    · have := g.sep l;omega
    · rw [l] at z
      exact Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega))
    have := g.sep l;omega
  have pay : b*2 ≤ (downs v (site R D a) (D*b)).card := by
    simpa using Fintype.card_le_of_injective f inj
  have ha : 1 ≤ site R D a := le_trans (le_trans (by decide : 1 ≤ 2) g.start) (Nat.le_add_right _ _)
  rw [top,Powers.actualCount law hk ha]
  change _ ≤ changes v (site R D a) (D*b) + _
  have z := count_down v (site R D a) (D*b)
  have h : BCert.Second.Gap.unit (v (site R D a)) ≤ 1 := by
    unfold BCert.Second.Gap.unit;split <;> omega
  omega

#print axioms mark_of_divisor
#print axioms obtain_stripe
#print axioms local_load

end BCert.Row12.Falling.Grid
