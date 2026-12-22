import OddAdvance
import OddWindow

/- Complete one-step dichotomy. This establishes a finite criterion for
   the proposed parity propagation, not existence of a seed for every b. -/
namespace BCert.OddRow
open EvenRay (triple)
variable {L : Set Pos} {a b J : ℕ}

/-- One can start the seed window a+b earlier. Every hit from there has
    a first sum-step above J, where the middle row cannot block it. -/
theorem earlier (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (lt : a<b)
    (stop : Stop L a (b-a) J) :
    Window L a b J ↔ Window L a b (J-(a+b)) := by
  rw [←seed_window law oa ob lt,←seed_window law oa ob lt]
  constructor
  · rintro ⟨n,hn,on',yes⟩
    exact ⟨n,by omega,on',yes⟩
  rintro ⟨n,hn,on',yes⟩
  exact ⟨n+(a+b),by omega,by omega,sum_move law (by omega) lt (by omega) yes
    (stop.2 _ (by omega) (by omega))⟩

theorem reaches_iff (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (lt : a<b)
    (cop : a.Coprime b) (cols : Bridge L a (b-a) J) :
    (∃ N, FromOdd L a b N) ↔ Window L a b J := by
  rw [←seed_window law oa ob lt]
  constructor
  · rintro ⟨N,f⟩
    exact ⟨2*(J+N)+1,by omega,by omega,(f _ (by omega)).mpr (by omega)⟩
  rintro ⟨r,hr,odd,hit⟩
  exact advance law oa ob lt cop cols hr odd hit

theorem transition (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (big : 2*a<b)
    (cop : a.Coprime b) (bound : b-a≤J)
    (size : (b-a)%4=0 ∨ (2*a<b-a ∧ PairWindow.pair (b-a) a ∈ L))
    (prev : FromOdd L a (b-a-a) J) :
    Bridge L a (b-a) J ∧
    ((∃ N, FromOdd L a b N) ↔ Window L a b (J-(a+b))) ∧
    (¬Window L a b (J-(a+b)) → ∀ n>J+b,
      triple L a b n ↔ n%2=0 ∧ ¬triple L a (b-a) n) := by
  have lt : a<b := by omega
  have cols := bridge law oa (by omega : (b-a)%2=0) (by omega) bound size prev
  have e := earlier law oa ob lt cols.gone
  exact ⟨cols,(reaches_iff law oa ob lt cop cols).trans e,
    fun miss _ hn => fallback law oa ob lt (fun u => miss (e.mp u)) hn⟩

/-- For b=7,13,19,... only the finite odd-hit question remains at each step.
    The lower row must already agree with odd parity above J. -/
theorem three (law : IsPSet L) (hb : b%6=1) (lo : 7≤b) (bound : b-3≤J)
    (prev : FromOdd L 3 (b-6) J) :
    Bridge L 3 (b-3) J ∧
    ((∃ N, FromOdd L 3 b N) ↔ Window L 3 b (J-(3+b))) ∧
    (¬Window L 3 b (J-(3+b)) → ∀ n>J+b,
      triple L 3 b n ↔ n%2=0 ∧ ¬triple L 3 (b-3) n) := by
  have cop : Nat.Coprime 3 b := by
    change Nat.gcd 3 b = 1
    rw [Nat.gcd_rec, show b%3=1 by omega]
    decide
  have p : FromOdd L 3 (b-3-3) J := by
    rw [show b-3-3=b-6 by omega]
    exact prev
  apply transition law (by decide) (by omega) (by omega) cop bound _ p
  by_cases e : b=7
  · exact Or.inl (by omega)
  exact Or.inr ⟨by omega,pair_three law (by omega)⟩

#print axioms earlier
#print axioms reaches_iff
#print axioms transition
#print axioms three
end BCert.OddRow
