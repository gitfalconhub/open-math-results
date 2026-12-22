import SeedPairs
namespace BCert.RaySeed
open Multiset PairWindow RayGap RaySymbolic
variable {L : Set BCert.Pos} {k n j : ℕ}

def Site (L : Set BCert.Pos) (k j : ℕ) : Prop := RaySymbolic.sample L k 1 (2*j)

private theorem row_one (law : BCert.IsPSet L) (hk : 0<k) (x : ℕ) :
    RaySymbolic.sample L k 1 x ↔ x%2=0 ∧ pair (2*k) (x+4*k) ∈ L := by
  let z := x+4*k
  have pz : 0<z := by unfold z;omega
  have clk (n : ℕ) (hn : 1≤n) : triple L (2*k) 1 (n+4*k) ↔ triple L (2*k) 1 n := by
    rw [show 4*k=2*(2*k) by omega]
    exact EvenRay.one law (by omega) (by omega) _ hn
  have e : RaySymbolic.sample L k 1 x ↔ triple L (2*k) 1 z := by
    unfold RaySymbolic.sample
    apply same clk _ pz
    · unfold z
      rw [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.add_mod_right]
    · have := Nat.le_mul_of_pos_left (bound (2*k) 1+1) (by omega : 0<4*k)
      omega
  have E : z ::ₘ 1 ::ₘ (2*k) ::ₘ (0 : BCert.Pos) = BacherTriple.tri 1 (2*k) z := by
    rw [cons_swap z 1,cons_swap z (2*k)]
  rw [e]
  unfold triple
  rw [E,BacherTriple.triple_outcome law (by omega : 0<2*k) pz]
  change ((2*k)%2=1 ∧ z%2=1) ∨ ((2*k)%2=0 ∧ z%2=0 ∧ pair (2*k) z ∈ L) ↔ _
  rw [show (2*k)%2=0 by omega,show z%2=x%2 by unfold z;omega]
  simp [z]

theorem at_odd (law : BCert.IsPSet L) (hk : 0<k) (x : ℕ) (odd : x%2=1) :
    ¬RaySymbolic.sample L k 1 x := fun v => by
  have := ((row_one law hk x).mp v).1
  omega

theorem site_rep (law : BCert.IsPSet L) (hk : 0<k) (j : ℕ) :
    Site L k j ↔ pair k (j+2*k) ∈ L := by
  unfold Site
  rw [row_one law hk, and_iff_right (by omega : (2*j)%2=0),
    show 2*j+4*k=2*(j+2*k) by omega,twice law]

theorem site_pos (law : BCert.IsPSet L) (hk : 0<k) (hj : 0<j) :
    Site L k j ↔ pair k j ∈ L := by
  rw [site_rep law hk,PairWindow.swap k,PairWindow.swap k j]
  simpa using PairWindow.shift_pair law hk hj 1

theorem site_flip (law : BCert.IsPSet L) (hk : 0<k) (j : ℕ) :
    Site L k (j+k) ↔ ¬Site L k j := by
  rw [site_rep law hk,site_rep law hk,show j+k+2*k=j+2*k+k by omega,
    PairWindow.swap k,PairWindow.swap k (j+2*k),
    PairWindow.subtract law (j+2*k) k (by omega) hk]

theorem site_clock (law : BCert.IsPSet L) (hk : 0<k) (j : ℕ) :
    Site L k (j+2*k) ↔ Site L k j := by
  rw [show j+2*k=j+k+k by omega,site_flip law hk,site_flip law hk,not_not]

theorem site_zero (law : BCert.IsPSet L) (hk : 0<k) : Site L k 0 := by
  have d : ¬Site L k (0+k) := by
    rw [Nat.zero_add,site_pos law hk hk]
    exact PairWindow.diag law _ hk
  exact not_not.mp (fun h => d ((site_flip law hk 0).mpr h))

def Interval (L : Set BCert.Pos) (k : ℕ) : Prop :=
  ∃ c, c<2*k ∧ ∀ j<k, Site L k (c+j)

theorem seed_interval (law : BCert.IsPSet L) (hk : 0<k) :
    HasSegment L k 1 ↔ Interval L k := by
  constructor
  · rintro ⟨r,l,hr,h⟩
    rw [Nat.div_eq_of_lt (by omega : 1<2*k)] at hr
    obtain ⟨u,rfl⟩ : ∃ u,r=2*u := ⟨r/2,by omega⟩
    refine ⟨u%(2*k), Nat.mod_lt _ (by omega),fun j hj => ?_⟩
    have E : (u%(2*k)+j)%(2*k)=(u+j)%(2*k) := by rw [Nat.mod_add_mod]
    have g := (h.2 _ hj).1
    unfold column at g
    rw [Nat.mul_one,←Nat.mul_add] at g
    exact (same (fun i _ => site_clock law hk i) (Nat.zero_le _) (Nat.zero_le _) E).mpr g
  · rintro ⟨c,_,h⟩
    refine ⟨2*c,0,by rw [Nat.div_eq_of_lt (by omega : 1<2*k)];omega,hk,
      fun j hj => ⟨?_,?_,?_,?_⟩⟩
    · unfold column
      rw [Nat.mul_one,←Nat.mul_add]
      exact h j hj
    · exact at_odd law hk _ (by omega)
    · unfold column
      rw [Nat.mul_one,←Nat.mul_add,show c+(k+j)=c+j+k by omega]
      exact fun z => ((site_flip law hk (c+j)).mp z) (h j hj)
    · exact iff_of_false (at_odd law hk _ (by omega)) (by omega)

#print axioms seed_interval
end BCert.RaySeed
