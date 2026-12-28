import Rotate
import RotateTest

/- A certified successful residue in the primitive triple row and a
   single failing two-pile rotation suffice at every scale. The triples
   use LocalWindow and PairRecovery unchanged. -/
namespace BCert.LocalWindow
open _root_.BCert.Single PairWindow

def rotationTrial (old b : Book) (z : Build.Hint) (x : ℕ) : Bool :=
  let D := 2 * Nat.lcm z.big z.small
  works old b (Build.entry z) x (z.period*D) &&
    (Build.entry z).any fun a => [1,2].any fun t =>
      !(shortValue (3*a) (3*x+t*D))

def rotationRow (old b : Book) (width : ℕ) (z : Build.Hint) : Bool :=
  decide (0 < z.small ∧ z.small < z.big ∧ 0 < z.witness) &&
    (List.range width).any fun i => rotationTrial old b z (z.witness+i)

def onScale (s : List ℕ) (z : Build.Hint) : Bool :=
  let d := s.headD 0 / z.big
  decide (0 < d ∧ s = [d*z.big,d*z.small])

def rotationBook (old b : Book) (h width : ℕ) (plan : List Build.Hint) : Bool :=
  let wins := plan.filter (rotationRow old b width)
  (pairs h).all fun s => test old s false || wins.any (onScale s)

variable {old b : Book} {h B width k m d p x : ℕ} {z : Build.Hint}
  {plan : List Build.Hint}

theorem rotationTrial_ok (hb : valid old B=true) (ok : check old b h=true)
    (pos : 0 < z.small) (lt : z.small < z.big)
    (trial : rotationTrial old b z x=true) (pd : 0 < d)
    (step : ∃ M : ℕ, ∀ y ≥ M,
      Extends [d*z.big,d*z.small] (y+p) ↔ Extends [d*z.big,d*z.small] y) :
    Nat.lcm (2*(d*z.big)) (2*(d*z.small)) ∣ p := by
  simp only [rotationTrial,Bool.and_eq_true,List.any_eq_true,Bool.not_eq_true'] at trial
  obtain ⟨worksOK,a,mem,t,_,fail⟩ := trial
  let R := Nat.lcm z.big z.small
  have line := progression hb ok worksOK
  simp only [works,Bool.and_eq_true,decide_eq_true_eq] at worksOK
  obtain ⟨nd,px,_⟩ := worksOK.1.1.1
  have positive (u : ℕ) (m : u ∈ Build.entry z) : 0 < u := by
    simp [Build.entry] at m
    omega
  have upper (u : ℕ) (m : u ∈ Build.entry z) : u ∣ R := by
    simp [Build.entry] at m
    rcases m with rfl|rfl
    · exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_lcm_right _ _
  have least (q : ℕ) (all : ∀ u ∈ Build.entry z, u ∣ q) : R ∣ q :=
    Nat.lcm_dvd (all z.big (by simp [Build.entry])) (all z.small (by simp [Build.entry]))
  have many : ∀ M : ℕ, ∃ n > M, Extends (Build.entry z) n ∧ n ≡ x [MOD 2*R] := by
    intro M
    obtain ⟨gt,hit⟩ := line M
    refine ⟨_,gt,hit,?_⟩
    change x+z.period*(2*R)*(M+1) ≡ x [MOD 2*R]
    rw [Nat.mul_comm z.period (2*R),Nat.mul_assoc]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  obtain ⟨L,law⟩ := exists_game
  have bad : pair (3*a) (3*x+t*(2*R)) ∉ L := by
    have pa := positive a mem
    intro g
    have e := (shortValue_ok law (by omega : 0 < 3*a)
      (by omega : 0 < 3*x+t*(2*R))).mp g
    exact Bool.noConfusion (fail.symm.trans e)
  rw [Nat.lcm_mul_left,Nat.lcm_mul_left]
  exact scale_period_of_rotation law pd nd positive mem
    (Nat.lcm_pos (lt_trans pos lt) pos) upper least px many bad step

theorem rotationBook_ok (hb : valid old B=true) (ok : check old b h=true)
    (book : rotationBook old b h width plan=true) (pm : 0 < m) (lt : m < k) (le : k ≤ h)
    (good : Good (members [k,m])) (pd : 0 < d)
    (step : ∃ M : ℕ, ∀ y ≥ M, Extends [d*k,d*m] (y+p) ↔ Extends [d*k,d*m] y) :
    Nat.lcm (2*(d*k)) (2*(d*m)) ∣ p := by
  have pair : [k,m] ∈ pairs h := by
    exact List.mem_flatMap.mpr ⟨k,memRange (by omega) (by omega),
      List.mem_map.mpr ⟨m,memRange pm (by omega),rfl⟩⟩
  have t := List.all_eq_true.mp book _ pair
  rw [Bool.or_eq_true] at t
  rcases t with fail|pass
  · exact Bool.noConfusion ((Single.correct hb (by simp;omega) fail).mp good)
  obtain ⟨z,mem,sc⟩ := List.any_eq_true.mp pass
  have yes := (List.mem_filter.mp mem).2
  simp only [rotationRow,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at yes
  obtain ⟨⟨pos,sm,_⟩,i,_,trial⟩ := yes
  let f := k / z.big
  change decide (0 < f ∧ [k,m] = [f*z.big,f*z.small]) = true at sc
  obtain ⟨pf,eq⟩ := of_decide_eq_true sc
  have e : [d*k,d*m] = [(d*f)*z.big,(d*f)*z.small] := by
    simpa only [List.map_cons,List.map_nil,Nat.mul_assoc] using
      congrArg (List.map (d * ·)) eq
  rw [e] at step
  have res := rotationTrial_ok hb ok pos sm trial (Nat.mul_pos pd pf) step
  simp only [List.cons.injEq] at e
  rw [e.1,e.2.1]
  exact res

#print axioms rotationTrial_ok
#print axioms rotationBook_ok
end BCert.LocalWindow
