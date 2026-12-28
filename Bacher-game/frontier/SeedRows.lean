import SeedStart

/-!
Losing positions four columns apart. The ratio-two strip pays for
two of the four moves from each even position in the third row.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x c s h : ℕ}

theorem seedProgression (law : IsPSet L) (go : Seed L x h) (pc : 0 < c) :
    Q L x (3*x) ((4*c+3)*x-h) := by
  obtain ⟨px,gap⟩ := go.space
  have ex := go.ex
  have eh := go.eh
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases z : c=0
    · subst c
      exact go.seven
    have old := ih (by omega)
    have big := Nat.mul_le_mul_right x (by omega : 7 ≤ 4*c+3)
    have eq : (4*(c+1)+3)*x=(4*c+3)*x+4*x := by ring
    have l : (4*(c+1)+3)*x=4*(c+1)*x+3*x := Nat.add_mul _ _ _
    have es := evenMul ex (4*(c+1)+3)
    have second : Q L x (2*x) ((4*(c+1)+3)*x-h-1) :=
      secondStrip (c:=c+1) law (by omega) ex (by omega) (by omega) (by omega) (by omega)
    apply evenStep law (by omega) ex (by omega) (by omega) (by omega) (by omega)
    · apply dropMiddle law (by omega) (by omega)
      rw [show 3*x-x=2*x by omega]
      exact second
    · rw [show 3*x-x=2*x by omega]
      exact down₃ law (by omega) second
    · apply subtract₃ (t:=3*x) law (by simp) (by omega) (by omega)
      rw [show (4*(c+1)+3)*x-h-x-3*x=(4*c+3)*x-h by omega]
      exact old
    · apply subtract₃ (t:=x) law (by simp) (by omega) (by omega)
      rw [show (4*(c+1)+3)*x-h-3*x-x=(4*c+3)*x-h by omega]
      exact old

/-- Every even column from four on can reach the progression or is
    reachable from its first term. -/
theorem seedEven (law : IsPSet L) (go : Seed L x h) (lo : 4 ≤ s) (es : s%2=0) :
    ¬ Q L x (3*x) (s*x-h) := by
  obtain ⟨px,gap⟩ := go.space
  by_cases four : s=4
  · subst s
    intro bad
    apply subtract₃ (t:=3*x) law (by simp) (by omega) (by omega) _ go.seven
    rwa [show 7*x-h-3*x=4*x-h by omega]
  by_cases six : s=6
  · subst s
    intro bad
    apply subtract₃ (t:=x) law (by simp) (by omega) (by omega) _ go.seven
    rwa [show 7*x-h-x=6*x-h by omega]
  let c:=s/4-1
  have pc : 0 < c := by unfold c;omega
  have tall := Nat.mul_le_mul_right x lo
  by_cases r : s%4=0
  · have eq : s*x=(4*c+3)*x+x := by
      rw [←Nat.succ_mul,show (4*c+3).succ=s by unfold c;omega]
    apply subtract₃ (t:=x) law (by simp) (by omega) (by omega)
    rw [show s*x-h-x=(4*c+3)*x-h by omega]
    exact seedProgression law go pc
  have eq : s*x=(4*c+3)*x+3*x := by
    rw [←Nat.add_mul,show 4*c+3+3=s by unfold c;omega]
  apply subtract₃ (t:=3*x) law (by simp) (by omega) (by omega)
  rw [show s*x-h-3*x=(4*c+3)*x-h by omega]
  exact seedProgression law go pc

/-- A second way of paying the predecessor cost in the fourth row. -/
theorem seedBetween (law : IsPSet L) (go : Seed L x h)
    (base : Q L x (4*x) (4*x-h)) (n : ℕ) :
    Q L x (4*x) ((8*n+4)*x-h) := by
  obtain ⟨px,gap⟩ := go.space
  have ex := go.ex
  have eh := go.eh
  induction n with
  | zero => simpa using base
  | succ n ih =>
    have tall := Nat.mul_le_mul_right x (by omega : 4 ≤ 8*n+4)
    have eq : (8*(n+1)+4)*x=(8*n+4)*x+8*x := by ring
    have b : (8*(n+1)+4)*x=2*(n+1)*(4*x)+4*x := by ring
    have es := evenMul ex (8*(n+1)+4)
    apply evenStep law (by omega) ex (by omega) (by omega) (by omega) (by omega)
    · exact start (j:=2*(n+1)) law (by omega) ex (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · rw [show 4*x-x=3*x by omega]
      exact seedEven law go (by omega) (by omega)
    · apply dropMiddle law (by omega) (by omega)
      have prior : (8*(n+1)+4)*x=(4*(2*(n+1))+3)*x+x := by ring
      rw [show 4*x-x=3*x by omega,
        show (8*(n+1)+4)*x-h-x=(4*(2*(n+1))+3)*x-h by omega]
      exact seedProgression law go (by omega)
    · apply subtract₃ (t:=4*x) law (by simp) (by omega) (by omega)
      rw [show (8*(n+1)+4)*x-h-4*x-4*x=(8*n+4)*x-h by omega]
      exact ih

#print axioms seedProgression
#print axioms seedEven
#print axioms seedBetween
end BCert.Chain
