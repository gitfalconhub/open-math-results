import TwinCourse

/-!
Synchronize the rows 2n+1 and 2n. Their primitive indices are 2n+1 and n,
respectively, with different scales. Keep both primitive indices invertible
throughout the Chinese-remainder construction.
-/
namespace BCert.Row12.Neighbors
open Progression UnitRows PairWindow
variable {L : Set Pos} {n k r : ℕ} {b : Bool}

def index (upper : Bool) (n : ℕ) := if upper then n else 2*n+1
def scale (upper : Bool) : ℕ := if upper then 2 else 1
def row (upper : Bool) (n : ℕ) := scale upper * index upper n

theorem row_eq (b : Bool) (n : ℕ) :
    row b n = if b then 2*n else 2*n+1 := by
  cases b <;> simp [row,index,scale]

theorem transport (b : Bool) (h : r ≡ n [MOD k]) :
    index b r ≡ index b n [MOD k] := by
  cases b
  · exact (h.mul_left 2).add_right 1
  exact h

structure Path where
  m : ℕ
  a : ℕ
  cut : ℕ
  pos : 0 < m
  even : 2 ∣ m
  left : a.Coprime m
  right : (2*a+1).Coprime m

def Path.has (s : Path) (n : ℕ) : Prop :=
  s.cut < n ∧ n ≡ s.a [MOD s.m]

def Path.refines (s t : Path) : Prop := ∀ n, s.has n → t.has n

variable {s t : Path}

theorem Path.units (h : s.has n) (b : Bool) : (index b n).Coprime s.m := by
  apply (transport b h.2).gcd_eq.trans
  cases b
  · exact s.right
  exact s.left

theorem Path.odd (h : s.has n) (b : Bool) : index b n % 2 = 1 :=
  Nat.odd_iff.mp (Nat.coprime_two_right.mp ((units h b).of_dvd_right s.even))

theorem Path.above (s : Path) (k : ℕ) : ∃ n, k<n ∧ s.has n := by
  refine ⟨s.a+s.m*(k+s.cut+1),?_,?_,Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
  all_goals
    have a := Nat.mul_le_mul_right (k+s.cut+1) s.pos
    omega

/-- A hit expressed in the common coordinate, preserving the two units. -/
def Gate (L : Set Pos) (b : Bool) (n : ℕ) :=
  ∃ z r : ℕ, z.Coprime (index b n) ∧ (2*z+1).Coprime (index b n) ∧
    r ≡ index b z [MOD index b n] ∧ 0<r ∧ r%2=1 ∧
    pair (index b n) r ∈ L ∧ Probe L (scale b) (index b n) r

theorem advance (law : IsPSet L) (h : s.has n) (entry : Gate L b n) :
    ∃ t : Path, t.refines s ∧ ∀ y, t.has y → n<y ∧
      Good (members [4*row b y,4*row b n,2,1]) := by
  obtain ⟨z,r,l,rr,eq,pr,odd,both⟩ := entry
  have unit := Path.units h b
  have ok := Path.odd h b
  obtain ⟨a,old,new⟩ := Nat.chineseRemainder unit.symm s.a z
  let t : Path := ⟨s.m*(index b n),a,s.cut+n+spot (scale b) (index b n) r,
    Nat.mul_pos s.pos (by omega),dvd_mul_of_dvd_left s.even _,
    Nat.Coprime.mul_right (old.gcd_eq.trans s.left) (new.gcd_eq.trans l),
    Nat.Coprime.mul_right (((old.mul_left 2).add_right 1).gcd_eq.trans s.right)
      (((new.mul_left 2).add_right 1).gcd_eq.trans rr)⟩
  have ref : t.refines s := by
    rintro y ⟨gt,em⟩
    change s.cut+n+spot (scale b) (index b n) r<y at gt
    exact ⟨by omega,(Nat.ModEq.of_mul_right (index b n) em).trans old⟩
  refine ⟨t,ref,?_⟩
  intro y hy
  have gy := hy.1
  change s.cut+n+spot (scale b) (index b n) r<y at gy
  have ny : y ≡ z [MOD index b n] := (Nat.ModEq.of_mul_left s.m hy.2).trans new
  have eo : index b y ≡ r [MOD 2] := (Path.odd (ref y hy) b).trans odd.symm
  have ey : index b y ≡ r [MOD 2*(index b n)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ok))).mp
        ⟨eo,(transport b ny).trans eq.symm⟩
  have up : y ≤ index b y := by unfold index;split <;> omega
  have pd : 0 < scale b := by cases b <;> decide
  exact ⟨by omega,carry pd (by omega) (by omega) ey ((test law pd (by omega) pr).mpr both)⟩

#print axioms advance
end BCert.Row12.Neighbors
