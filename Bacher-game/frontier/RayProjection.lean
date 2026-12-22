import RayParity

namespace BCert.RayProjection
open PairWindow (pair)
open EvenRay (Clock)
open Multiset

def triple (L : Set Pos) (a b n : ℕ) : Prop := n ::ₘ b ::ₘ a ::ₘ 0 ∈ L

variable {L : Set Pos} {a b x u v p M : ℕ}

def start (a b : ℕ) := b*(3*a+b)

structure Ray (a b : ℕ) : Prop where
  ha : 2 ≤ a
  lt : a < b
  even : a%2=0
  residue : b%a=1 ∨ b%a=a-1
  soon : ∀ {L : Set Pos}, IsPSet L → Clock a (start a b) (triple L a b)

def Column (L : Set Pos) (a b u : ℕ) := pair u a ∈ L ∧ triple L a b u

def Hit (L : Set Pos) (a b u : ℕ) := Column L a b u ∧ pair u b ∈ L

def Window (a b u : ℕ) := start a b ≤ u ∧ u < start a b + 2*a

theorem Ray.large (h : Ray a b) : b < start a b := by
  have := h.lt
  exact lt_of_lt_of_le (by have := h.ha;omega : b < 3*a+b)
    (Nat.le_mul_of_pos_left _ (by omega))

theorem Ray.cop (h : Ray a b) : a.Coprime b :=
  (parameters h.ha h.even h.residue).1

theorem Ray.odd (h : Ray a b) : b%2=1 :=
  (parameters h.ha h.even h.residue).2

theorem Ray.reduce (h : Ray a b) (x : ℕ) :
    ∃ u, Window a b u ∧ u ≡ x [MOD 2*a] := by
  have a2 := h.ha
  let r := x%(2*a)
  let t := start a b
  have lo : r < 2*a := Nat.mod_lt _ (by omega)
  let j := (t+2*a-1-r)/(2*a)
  have m : t+2*a-1-r = (t+2*a-1-r)%(2*a)+2*a*j :=
    (Nat.mod_add_div _ _).symm
  have ml := Nat.mod_lt (t+2*a-1-r) (by omega : 0<2*a)
  refine ⟨r+2*a*j,⟨?_,?_⟩,?_⟩
  · change t ≤ _;omega
  · change _ < t+2*a;omega
  change (r+2*a*j)%(2*a)=x%(2*a)
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]


theorem same (law : IsPSet L) (h : Ray a b) (hx : start a b ≤ x)
    (hu : start a b ≤ u) (e : x ≡ u [MOD 2*a]) :
    Column L a b x ↔ Column L a b u := by
  have hi := h.large
  have ha := h.ha
  have c := h.soon law
  exact and_congr (PairWindow.pair_same law (by omega) (by omega) (by omega) e)
    (c.congr hx hu e)

theorem realize (law : IsPSet L) (h : Ray a b) (u M : ℕ) :
    ∃ x > M, start a b ≤ x ∧ x ≡ u [MOD 2*a] ∧ pair x b ∈ L ∧ Safe b x := by
  have ha := h.ha
  have lt := h.lt
  obtain ⟨v,pv,par,ok,s⟩ := partner law (by omega : 2<b) h.odd u
  obtain ⟨x,big,e,f⟩ := lift (by omega) (by omega) h.cop par (M+start a b)
  exact ⟨x,by omega,by omega,e,
    (PairWindow.pair_same law (by omega) (by omega) pv f).mpr ok,(safe_same f).mpr s⟩

/-- This equivalence works for every additional requirement that depends
    only on the residue modulo 2a. The b test can always be met safely. -/
theorem project (law : IsPSet L) (h : Ray a b) {F : ℕ → Prop}
    (inv : ∀ {x y}, x ≡ y [MOD 2*a] → (F x ↔ F y)) :
    (∀ M : ℕ, ∃ x > M, Hit L a b x ∧ F x ∧ Safe b x) ↔
    ∃ u, Window a b u ∧ Column L a b u ∧ F u := by
  constructor
  · intro many
    obtain ⟨x,big,⟨pass,_⟩,fx,_⟩ := many (start a b)
    obtain ⟨u,w,e⟩ := h.reduce x
    exact ⟨u,w,(same law h w.1 big.le e).mpr pass,(inv e).mpr fx⟩
  rintro ⟨u,w,c,f⟩ M
  obtain ⟨x,gt,high,e,p,s⟩ := realize law h u M
  exact ⟨x,gt,⟨(same law h high w.1 e).mpr c,p⟩,(inv e).mpr f,s⟩

#print axioms Ray.reduce
#print axioms same
#print axioms realize
#print axioms project
end BCert.RayProjection
