import JointEvaluate
import Row12Admission

/-! Evaluate two-heap compatibility over {1,2} at an arbitrary limit.
The zero-limit version uses exactly the aligned four-pile test. -/

namespace BCert.Row12
open BCert.Residues

def initial : Finset ℕ := {1,2}

theorem baseJoint (p y : ℕ) : Joint initial (4*p) y ↔ Accept p y := by
  have eq : insert y (insert (4*p) (initial : Set ℕ)) = members [y,4*p,2,1] := by
    ext t
    simp [initial,members,or_comm,or_assoc]
  rw [Joint,eq,Accept]

theorem sample (ξ : Residues) {p : ℕ} (hp : 0<p) :
    Near ξ (Joint initial (4*p)) ↔ Accept p (8*p*(p+1)+ξ.val (8*p)) := by
  have e : Joint initial (4*p) = Accept p := funext fun _ => propext (baseJoint _ _)
  rw [e]
  have h : Start p ≤ 8*p*(p+1)+ξ.val (8*p) := by
    rw [start_eq]
    ring_nf
    omega
  exact evaluate (by omega : 0 < 8*p) (fun _ hn => accept_step hp hn) h Nat.ModEq.modulus_mul_add

def Compatible (ξ : Residues) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 2 < f i) ∧ Tends ξ f ∧
    ∀ i j : ℕ, i < j → Good (members [f j,f i,2,1])

theorem common_limit (ξ : Residues) :
    Compatible ξ ↔ Near ξ (fun x => Near ξ (Joint initial x)) := by
  have e (x y : ℕ) : Joint initial x y = Good (members [y,x,2,1]) := by
    unfold Joint
    congr 1
    ext t
    simp [initial,members,or_left_comm,or_comm]
  have s : initial.sup id = 2 := by decide
  have pos : ∀ a ∈ initial, 0<a := by intro a ha;simp [initial] at ha;omega
  simpa only [e,s,Compatible] using (joint_limit_iff ξ initial pos).symm

theorem compatible_iff (ξ : Residues) :
    Compatible ξ ↔ Near ξ (fun x => ∃ p, 0<p ∧ x=4*p ∧
      Accept p (8*p*(p+1)+ξ.val (8*p))) := by
  rw [common_limit]
  constructor
  · intro near m pm b
    obtain ⟨x,hx,c,P⟩ := near m pm (b+8)
    obtain ⟨y,_,_,G⟩ := P m pm x
    have h : 4 ∣ x := Two.obstruction (S:=insert y (insert x (initial : Set ℕ))) G
      (by simp [initial]) (b:=1) (by simp [initial]) (by decide)
      (by simp) (by unfold Two.threshold;omega)
    obtain ⟨p,rfl⟩ := h
    exact ⟨_,by omega,c,p,by omega,rfl,(sample ξ (by omega : 0<p)).mp P⟩
  intro near m pm b
  obtain ⟨x,hx,c,p,hp,rfl,P⟩ := near m pm b
  exact ⟨_,hx,c,(sample ξ hp).mpr P⟩

def zeroPhase : Residues :=
  ⟨fun _ => 0,fun _ pm => pm,fun _ _ _ _ _ => Nat.ModEq.rfl⟩

/-- At the zero phase every prescribed divisor has to occur in at least
    one successful p. This automatically gives unboundedly many. -/
theorem zero_iff :
    Compatible zeroPhase ↔ ∀ m : ℕ, 0 < m → ∃ p, 0<p ∧ m ∣ p ∧ aligned p (p+1) := by
  rw [compatible_iff]
  constructor
  · intro h m pm
    obtain ⟨x,_,c,p,hp,rfl,a⟩ := h (4*m) (by omega) 0
    have d : 4*m ∣ 4*p := Nat.modEq_zero_iff_dvd.mp c
    exact ⟨p,hp,(Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp d,a⟩
  intro h m pm b
  obtain ⟨p,hp,dp,a⟩ := h (m*(b+1)) (Nat.mul_pos pm (by omega))
  have d : m ∣ 4*p := dvd_mul_of_dvd_right (dvd_trans (dvd_mul_right _ _) dp) _
  have l : b+1 ≤ p := Nat.le_of_dvd hp (dvd_trans (dvd_mul_left _ _) dp)
  exact ⟨4*p,by omega,Nat.modEq_zero_iff_dvd.mpr d,p,hp,rfl,a⟩

#print axioms sample
#print axioms compatible_iff
#print axioms zero_iff
end BCert.Row12
