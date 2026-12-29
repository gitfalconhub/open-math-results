import LeftCertificate

/-!
A single crossed H at (4,4) forces a predecessor key at the first 1010
observation. No other even/even crossed inputs are prescribed. The
coordinates for the public LeftCertificate.Field are given in PinWindow.
-/
namespace BCert.Row12.LeftCertificate.Pin

def clearE (p : Field) (a z : Nat) :=
  ¬p.E (a+1) z ∧ ¬p.E a (z-1) ∧ ¬p.H a (z-1)

def clearD (p : Field) (a z : Nat) :=
  ¬p.D (a+1) z ∧ ¬p.D a (z-1) ∧ ¬p.H a z

def band (a z : Nat) : Bool := 2 ≤ a && a ≤ 5 && 1 ≤ z && z ≤ 8
def view (a z : Nat) : Bool := a == 2 && 1 ≤ z && z ≤ 6

structure Laws (p : Field) (S : Nat → Nat → Prop) : Prop where
  west : p.T 2 0 → ¬p.T 3 0 ∧ ¬p.E 2 2
  obs : ∀ a z, view a z = true →
    (p.T a z ↔ ¬p.T (a+1) z ∧ ¬p.E a (z+a) ∧ ¬p.T a (z-1))
  exclE : ∀ a z, band a z = true → p.E a z → clearE p a z
  exclD : ∀ a z, band a z = true → p.D a z → clearD p a z
  off : ∀ a z, band a z = true → a%2=1 → z%2=0 → ¬p.E a z
  odd : ∀ a z, band a z = true → z%2=1 → (p.E a z ↔ clearE p a z)
  diagonal : ∀ a z, band a z = true → a%2=1 ∨ z%2=1 → (p.D a z ↔ clearD p a z)
  mixed : ∀ a z, band a z = true →
    (p.H a z ↔ ¬p.D (a+1) z ∧ ¬p.H (a+1) z ∧ ¬p.H a (z-1) ∧ ¬p.E a z)
  gateH : ∀ a z, band a z = true → S a z → ¬p.D a z ∧ (clearE p a z → p.E a z)

def alt (p : Field) (m : Nat) := ∀ j, j < m → (p.T 2 (2*j) ↔ j%2=0)
def zed (p : Field) (z : Nat) := p.D 3 z ∨ p.H 3 z

/-- A rise in the preceding sample and a projected pulse are both absent. -/
def quiet (p : Field) (z : Nat) :=
  (¬p.T 3 z → ¬p.T 3 (z+2)) ∧
  (zed p (z+3) → zed p (z+1) ∧ ¬zed p (z+2))

variable {p : Field} {S : Nat → Nat → Prop}

/-- A quiet sampled 10 forces the predecessor H and next E. -/
theorem rail (w : Laws p S) (z : Nat) (hz : z≤4) (ev : z%2=0)
    (q : quiet p z) (a : p.T 2 z) (b : ¬p.T 2 (z+2)) :
    p.H 2 (z+2) ∧ p.E 2 (z+4) := by
  have a' : ¬p.T 3 z ∧ ¬p.E 2 (z+2) := by
    by_cases zero : z=0
    · subst z
      exact w.west a
    have v := (w.obs 2 z (by simp [view];omega)).mp a
    exact ⟨v.1,v.2.1⟩
  have block : ¬p.T 2 (z+1) := fun h =>
    ((w.obs 2 (z+1) (by simp [view];omega)).mp h).2.2 a
  have next : p.E 2 (z+4) := Classical.byContradiction fun ne =>
    b ((w.obs 2 (z+2) (by simp [view];omega)).mpr ⟨q.1 a'.1,ne,block⟩)
  obtain ⟨_,e,h⟩ := w.exclE 2 (z+4) (by simp [band];omega) next
  refine ⟨?_,next⟩
  apply Classical.byContradiction
  intro miss
  have lower : p.E 3 (z+3) := Classical.byContradiction fun x =>
    e ((w.odd 2 (z+3) (by simp [band];omega) (by omega)).mpr ⟨x,a'.2,miss⟩)
  have noH := (w.exclE 3 (z+3) (by simp [band];omega) lower).2.2
  have diag : p.D 3 (z+3) := Classical.byContradiction fun x =>
    h ((w.mixed 2 (z+3) (by simp [band];omega)).mpr
      ⟨x,fun y => ((w.mixed 3 (z+3) (by simp [band];omega)).mp y).2.2.2 lower,miss,e⟩)
  have noD := (w.exclD 3 (z+3) (by simp [band];omega) diag).2.1
  have prev : p.H 2 (z+1) := Classical.byContradiction fun x =>
    miss ((w.mixed 2 (z+2) (by simp [band];omega)).mpr ⟨noD,noH,x,a'.2⟩)
  obtain ⟨nd,nh,_⟩ := (w.mixed 2 (z+1) (by simp [band];omega)).mp prev
  exact (q.2 (.inl diag)).1.elim nd nh

/-- Only the projected-pulse component of the central quiet condition
    and the rise or pulse conditions at the two outer sites are used. -/
theorem blocked (w : Laws p S) (high : S 4 4) (pat : alt p 4)
    (q₀ : quiet p 0) (q₂ : quiet p 2) (q₄ : quiet p 4) : False := by
  obtain ⟨h22,e24⟩ := rail w 0 (by decide) rfl q₀ ((pat 0 (by decide)).mpr rfl)
    (fun x => (by decide : ¬(1:Nat)%2=0) ((pat 1 (by decide)).mp x))
  have h26 := (rail w 4 (by decide) rfl q₄ ((pat 2 (by decide)).mpr rfl)
    (fun x => (by decide : ¬(3:Nat)%2=0) ((pat 3 (by decide)).mp x))).1
  have h25 := ((w.mixed 2 6 rfl).mp h26).2.2.1
  have h24 : ¬p.H 2 4 := fun x => ((w.mixed 2 4 rfl).mp x).2.2.2 e24
  have e25 : ¬p.E 2 5 := fun x => (w.exclE 2 5 rfl x).2.1 e24
  have z5 : zed p 5 := Classical.byContradiction fun x =>
    h25 ((w.mixed 2 5 rfl).mpr ⟨fun y => x (.inl y),fun y => x (.inr y),h24,e25⟩)
  have z4 := (q₂.2 z5).2
  have h34 : ¬p.H 3 4 := fun x => z4 (.inr x)
  obtain ⟨d44,gate⟩ := w.gateH 4 4 rfl high
  have d33 : p.D 3 3 := Classical.byContradiction fun x =>
    z4 (.inl ((w.diagonal 3 4 rfl (.inl rfl)).mpr ⟨d44,x,h34⟩))
  obtain ⟨d43,_,h33⟩ := w.exclD 3 3 rfl d33
  have h44 : p.H 4 4 := Classical.byContradiction fun x =>
    h34 ((w.mixed 3 4 rfl).mpr ⟨d44,x,h33,w.off 3 4 rfl rfl rfl⟩)
  obtain ⟨_,_,h43,e44⟩ := (w.mixed 4 4 rfl).mp h44
  have h32 := ((w.mixed 2 2 rfl).mp h22).2.1
  have e33 : p.E 3 3 := Classical.byContradiction fun x =>
    h33 ((w.mixed 3 3 rfl).mpr ⟨d43,h43,h32,x⟩)
  exact e44 (gate ⟨w.off 5 4 rfl rfl rfl,(w.exclE 3 3 rfl e33).1,h43⟩)

#print axioms rail
#print axioms blocked
end BCert.Row12.LeftCertificate.Pin
