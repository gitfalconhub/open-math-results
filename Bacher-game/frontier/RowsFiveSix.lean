import ChainPowers
import GridThirteen
import LiftGrid
import MiddleFit

/-!
The unresolved unit opening for the next two rows. For the short
interval use a thirteen-unit grid. In the middle interval use direct
bounds on the first change of quotient. Higher differences cover the rest.
-/
namespace BCert.Chain
open Magnify

structure Ready (x b : ℕ) : Prop where
  even : x%2=0
  large : 6708≤x
  four : Within x b
  tail : ∀ {L : Set Pos} {k s : ℕ}, IsPSet L → (k=5 ∨ k=6) →
    s≤b → x < 2*s → (s-k)%2=0 → ¬Q L x (k*x) (s*x-1)

variable {x b k s : ℕ} {L : Set Pos}

theorem Ready.linear (ex : x%2=0) (large : 6708≤x) (cap : 2*b≤x) : Ready x b :=
  ⟨ex,large,Or.inl (by omega),fun _ _ _ _ _ => by omega⟩

theorem powerReady (e : ℕ) :
    ∃ X : ℕ, 73020≤X ∧ ∀ x : ℕ, X≤x → x%2=0 → Ready x (x^e) := by
  obtain ⟨m,five⟩ := powerOpening 5 e (by decide)
  obtain ⟨n,six⟩ := powerOpening 6 e (by decide)
  obtain ⟨u,_,pre⟩ := withinPower e
  refine ⟨73020+m+n+u,by omega,?_⟩
  intro x large ex
  refine ⟨ex,by omega,pre x (by omega),?_⟩
  intro L k s law side hi high even
  rcases side with rfl|rfl
  · exact five law (by omega) ex (by omega) (by unfold margin;omega) hi even
  · exact six law (by omega) ex (by omega) (by unfold margin;omega) hi even

theorem Ready.reject (cap : Ready x b) (law : IsPSet L) (hi : s≤b)
    (kind : (k=5 ∧ 11 ≤ s ∧ s%2=1 ∧ s≠13 ∧ s≠15 ∧ s≠25) ∨
      (k=6 ∧ 12 ≤ s ∧ s%12=0)) : ¬Q L x (k*x) (s*x-1) := by
  by_cases high : x < 2*s
  · exact cap.tail law (by omega) hi high (by omega)
  let a := x/2
  have large := cap.large
  have ex := cap.even
  have scale : x=2*a := by unfold a;omega
  have fit : Fitted a k (s-k) := by
    by_cases small : s-k < 252
    · exact liftGrid (by omega) (by omega) (shortFiveSix small (by omega))
    exact middleFit (by omega) (by omega) (by omega)
  have no := highOfFit law (by omega) (by omega) (by omega) (by omega) fit
  rwa [show s-k+k=s by omega,←scale] at no

theorem Ready.fiveUnit (cap : Ready x b) (law : IsPSet L) (hi : s≤b)
    (lo : 11 ≤ s) (odd : s%2=1) : ¬Q L x (5*x) (s*x-1) := by
  have big := cap.large
  have ex := cap.even
  by_cases special : s=13 ∨ s=15 ∨ s=25
  · rcases special with rfl|rfl|rfl
    · exact start (j:=2) law (by omega) ex (by omega) (by omega) (by omega)
        (by decide) (by omega) (by omega)
    · exact start (j:=2) law (by omega) ex (by omega) (by omega) (by omega)
        (by decide) (by omega) (by omega)
    · exact start (j:=4) law (by omega) ex (by omega) (by omega) (by omega)
        (by decide) (by omega) (by omega)
  exact cap.reject law hi (by omega)

#print axioms Ready.linear
#print axioms powerReady
#print axioms Ready.reject
#print axioms Ready.fiveUnit
end BCert.Chain
