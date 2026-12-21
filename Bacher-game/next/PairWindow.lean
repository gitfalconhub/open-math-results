import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Ring

/- Bacher MO 401753. The move convention follows Sudharsan Rajendiran's
   statement. For the earlier determinant approach see Left to Solve PR 223090.
   We derive an inverse in the lower half of the residue interval. -/
namespace PairWindow
open Multiset
abbrev Pos := Multiset ℕ
def Move (s t : Pos) : Prop :=
  ∃ a b : ℕ, a ::ₘ b ::ₘ 0 ≤ s ∧ 0 < b ∧ b ≤ a ∧
    t = (if a = b then s.erase a else (a-b) ::ₘ s.erase a)
def IsPSet (L : Set Pos) : Prop :=
  ∀ s, s ∈ L ↔ ∀ t, Move s t → t ∉ L
def pair (x y : ℕ) : Pos := x ::ₘ y ::ₘ 0

variable {L : Set Pos}
theorem swap (x y : ℕ) : pair x y = pair y x := cons_swap x y _

private theorem take {a b x y : ℕ} (h : a ::ₘ b ::ₘ 0 ≤ pair x y) :
    a = x ∧ b = y ∨ a = y ∧ b = x := by
  have e := Multiset.eq_of_le_of_card_le h (by simp [pair])
  have m : a ∈ pair x y := mem_of_le h (by simp)
  simp only [pair,mem_cons,notMem_zero,or_false] at m
  unfold pair at e
  rcases m with rfl|rfl
  · left
    exact ⟨rfl,by simpa using e⟩
  · right
    rw [cons_swap x a] at e
    exact ⟨rfl,by simpa using e⟩

theorem subtract (h : IsPSet L) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    pair (x+y) y ∈ L ↔ pair x y ∉ L := by
  rw [h]
  constructor
  · intro a
    apply a
    refine ⟨x+y,y,le_rfl,hy,by omega,?_⟩
    simp [pair,Nat.ne_of_gt hx]
  · rintro hq q ⟨a,b,hab,_,hle,rfl⟩
    rcases take hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [pair,Nat.ne_of_gt hx] using hq
    · omega

theorem diag (h : IsPSet L) (x : ℕ) (hx : 0 < x) : pair x x ∉ L := by
  intro he
  apply (h _).mp he (x ::ₘ 0) ⟨x,x,le_rfl,hx,le_rfl,by simp [pair]⟩
  rw [h]
  rintro _ ⟨a,b,hab,_⟩
  have c := card_le_card hab
  simp at c

theorem gap (h : IsPSet L) (x d : ℕ) (hx : 0 < x) (hd : 0 < d) :
    pair (x+d) (x+d+d) ∈ L ↔ pair x (x+d) ∉ L := by
  have aux (a : ℕ) (ha : 0 < a) : pair a (a+d) ∈ L ↔ pair a d ∉ L := by
    rw [swap a (a+d), Nat.add_comm a d, subtract h d a hd ha, swap d a]
  rw [aux (x+d) (by omega), aux x hx, subtract h x d hx hd]

def flag (u v a b : ℕ) : Prop :=
  if u%2=0 then b%2=0 else if v%2=0 then a%2=1 else a%2=0

private theorem flips {u v a b : ℕ} (det : a*v=b*u+1) :
    (flag (u+v) v (a+b) b ↔ ¬flag u v a b) ∧
    (flag u (v+u) a (b+a) ↔ ¬flag u v a b) := by
  have h := congrArg (· % 2) det
  rw [Nat.mul_mod, Nat.add_mod (b*u), Nat.mul_mod b u] at h
  unfold flag
  rw [Nat.add_mod u v, Nat.add_mod a b, Nat.add_mod v u, Nat.add_mod b a]
  have ev : ∀ x : ℕ, x % 2 = 0 ∨ x % 2 = 1 := by intro x; omega
  rcases ev u with hu|hu <;> rcases ev v with hv|hv <;>
    rcases ev a with ha|ha <;> rcases ev b with hb|hb <;>
    simp [hu,hv,ha,hb] at h ⊢

def primitive (u v : ℕ) := ∀ c : ℕ, c ∣ u → c ∣ v → c = 1

theorem certificate (h : IsPSet L) (k : ℕ) (hk : 0 < k)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (g : primitive u v) :
    ∃ a b : ℕ, a ≤ u ∧ b < v ∧ a*v=b*u+1 ∧ (pair (k*u) (k*v) ∈ L ↔ flag u v a b) := by
  rcases lt_trichotomy u v with l|e|l
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_lt l
    have gg : primitive u (w+1) := fun c m n => g c m (by rw [Nat.add_assoc]; exact Nat.dvd_add m n)
    obtain ⟨a,b,ha,hb,D,F⟩ := certificate h k hk u (w+1) hu (by omega) gg
    refine ⟨a,b+a,ha,by omega,?_,?_⟩
    · rw [Nat.add_assoc _ w 1,Nat.mul_add, Nat.add_mul, D]; ring
    · rw [Nat.add_assoc _ w 1,Nat.mul_add,swap,Nat.add_comm (k*u),subtract h _ _ (Nat.mul_pos hk (by omega))
          (Nat.mul_pos hk hu),swap,F, Nat.add_comm u (w+1), (flips D).2]
  · subst v
    obtain rfl := g u (dvd_refl _) (dvd_refl _)
    exact ⟨1,0,by decide,by decide,by decide,by simp [flag,diag h k hk]⟩
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_lt l
    have gg : primitive (w+1) v := fun c m n => g c (by rw [Nat.add_assoc]; exact Nat.dvd_add n m) n
    obtain ⟨a,b,ha,hb,D,F⟩ := certificate h k hk (w+1) v (by omega) hv gg
    refine ⟨a+b,b,by omega,hb,?_,?_⟩
    · rw [Nat.add_assoc _ w 1, Nat.add_mul, D, Nat.mul_add]; ring
    · rw [Nat.add_assoc _ w 1,Nat.mul_add,Nat.add_comm (k*v),subtract h _ _ (Nat.mul_pos hk (by omega))
          (Nat.mul_pos hk hv),F,Nat.add_comm v (w+1),(flips D).1]
termination_by u+v
decreasing_by all_goals omega

theorem half_inverse (h : IsPSet L) (k : ℕ) (hk : 0 < k)
    (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (g : primitive u v)
    (ou : u%2=1) (ov : v%2=1) (p : pair (k*u) (k*v) ∈ L) :
    ∃ t : ℕ, 0 < t ∧ 2*t < u ∧ (t*(2*v))%u=1 := by
  obtain ⟨a,b,ha,_,det,win⟩ := certificate h k hk u v hu hv g
  have even : a%2=0 := by simpa [flag,ou,ov] using win.mp p
  have pos : 0 < a := by
    by_contra hz
    have : a=0 := by omega
    simp [this] at det
  refine ⟨a/2,by omega,by omega,?_⟩
  have t : a/2*2=a := by omega
  rw [←Nat.mul_assoc,t,det, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

#print axioms gap
#print axioms certificate
#print axioms half_inverse
end PairWindow
