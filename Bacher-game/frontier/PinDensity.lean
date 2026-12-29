import PinStrip
import PinCost

/-! A quantitative necessary condition for failure of the two-addition
family. The row gap is at most exponential in the number of bands,
with constants independent of their number and of the starting row. -/
namespace BCert.Row12.Falling.Grid
open Early Progression UnitRows
open BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {a b d n r k M R D m i : ℕ}

def mandatory (L : Set Pos) (k R D m : ℕ) : Prop :=
  5 ≤ k ∧ site R D m < k ∧ stripe L k R D m ∧ indexed L k R D m ∧
  ∀ a b, a+b ≤ m →
    4*b ≤ Ends.edges (Ends.atHeap L k) (site R D a) (site R D (a+b)) + 1

def origin : Course := ⟨15,14,0,by decide,by decide,by decide⟩

def inner (s : Course) : Course :=
  ⟨15*s.m,2,0,by have := s.positive;omega,by have := s.odd;omega,
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by have := s.odd;omega))⟩

theorem bounded (law : IsPSet L) (none : ¬Family) :
    ∃ (s : Course) (R D A C : ℕ), s.finer origin ∧ PinGrid L R D ∧ 2 ≤ A ∧ 2 ≤ C ∧
      ∀ m X, ∃ k, X < k ∧ k ≤ X+A*C^m ∧ s.has k ∧ mandatory L k R D m := by
  have pos : ∀ d ∈ ({1} : Finset ℕ), 0<d := by simp
  obtain ⟨s,sub,avoid⟩ := commonMiss law origin (fun _ => True) {1} pos
    (fun d hd x => none (Ladder.family (pos d hd) x))
  obtain ⟨R,D,g,w⟩ := pin_grid law none (inner s)
  obtain ⟨A,C,ha,hc,costed⟩ := cost s.m s.cut R D
  refine ⟨s,R,D,A,C,sub,g,ha,hc,?_⟩
  intro m X
  let n := site R D m
  obtain ⟨k,lo,hi,odd,t,al⟩ := align_crt s.odd (show 15 ∣ s.m from sub.1)
    (show s.a ≡ 14 [MOD 15] from sub.2.1) n (X+(2*n+20)^2+s.cut)
  have c : (2*n+20)^2+s.cut+4*s.m*joint s.m n ≤ A*C^m := costed m
  have hn : 2*n+20 ≤ (2*n+20)^2 := Nat.le_self_pow (by decide) _
  have row : s.has k := ⟨by omega,odd,t⟩
  have all (i : ℕ) (qi : i < m) : ∀ j, j<4 → 2*(site R D i+j) ∣ k+1 := by
    have z : site R D i + 4 ≤ n := g.sep qi
    have l : 2 ≤ site R D i := le_trans g.start (Nat.le_add_right _ _)
    exact four_sites s.odd l (g.even i) (w i).2.2 (by omega) al
  obtain ⟨st,inv⟩ := obtain_stripe law g odd (avoid 1 (by simp) k row trivial)
    (show (2*n+20)^2 ≤ 2*(k+1) by omega) all
  refine ⟨k,by omega,by omega,row,by omega,show n < k by omega,st,inv,?_⟩
  exact fun _ _ le => local_load law g (by omega) st le

theorem dyadic (law : IsPSet L) (none : ¬Family) :
    ∃ (s : Course) (R D A C : ℕ), s.finer origin ∧ PinGrid L R D ∧ 2 ≤ A ∧ 2 ≤ C ∧
      ∀ m X, A*C^m ≤ X → ∃ k, X < k ∧ k ≤ 2*X ∧ s.has k ∧ mandatory L k R D m := by
  obtain ⟨s,R,D,A,C,z,g,a,c,f⟩ := bounded law none
  refine ⟨s,R,D,A,C,z,g,a,c,?_⟩
  intro m X room
  obtain ⟨k,lo,hi,h,v⟩ := f m X
  exact ⟨k,lo,by omega,h,v⟩

#print axioms bounded
#print axioms dyadic

end BCert.Row12.Falling.Grid
