import DropProjected

/-! A key picks a real losing position of the preceding row.
Distinct times or distinct key indices get different last heaps.
A projected Z bit is assigned to its column or two columns east,
according to the bit immediately after it. -/
namespace BCert.Row12.Falling
open Travel BCert.Row12.Warm Early Progression BCert.Second
open BCert.Second.Gap (unit)
open scoped Classical
variable {L : Set Pos} {k j a n r s t u v x y : ℕ}

noncomputable def assign (L : Set Pos) (k z : ℕ) :=
  z + if Z (field L) (2*k-1) (z+1) then 0 else 2

def witness (L : Set Pos) (k j v b : ℕ) :=
  let y := mid k j v
  (E L (2*k-1) y ∧ b=2*y) ∨
    (E L (2*k-1) (y+2*k+2) ∧ b=2*(y+2*k+2)) ∨
    ∃ z, Z (field L) (2*k-1) z ∧ assign L k z = y ∧ b=2*z+1

theorem attach (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (p : key L k j v) : ∃ b, witness L k j v b := by
  rcases p with h|⟨_,h⟩|⟨h,w⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨h,rfl⟩)⟩
  let y := mid k j v
  have big : 3*(2*k) ≤ y := by
    have := Nat.mul_le_mul_left (2*k) (by omega : 3 ≤ 2*j+1)
    unfold y mid
    omega
  by_cases x : Z (field L) (2*k-1) y
  · exact ⟨2*y+1,.inr (.inr ⟨y,x,by unfold assign;rw [if_pos h];rfl,rfl⟩)⟩
  have z : ¬Z (field L) (2*k-1) (y-1) := w.resolve_right x
  have e := zTriple (m:=2*k-1) (j:=y) (Powers.dRule law) (by omega) (by omega)
  have f : Z (field L) (2*k-1) (y-2) := e.resolve_right (fun b => b.elim z x)
  refine ⟨2*(y-2)+1,.inr (.inr ⟨y-2,f,?_,rfl⟩)⟩
  change assign L k (y-2) = y
  rw [assign,show y-2+1=y-1 by omega,if_neg z]
  omega

theorem witness.real (p : witness L k j v x) :
    (x/2)%2=0 ∧ (P L (2*(2*k-1)) x ∨ P L (2*(2*k-1)+1) x) := by
  have ev : mid k j v%2=0 := by
    unfold mid
    rw [Nat.mul_assoc]
    omega
  rcases p with ⟨p,e⟩|⟨p,e⟩|⟨z,p,a,e⟩
  · exact ⟨by omega,.inl (e.symm ▸ p)⟩
  · exact ⟨by omega,.inl (e.symm ▸ p)⟩
  refine ⟨?_,?_⟩
  · unfold assign at a
    split at a <;> omega
  rw [e]
  exact p.symm

theorem lower_upper (p : witness L k j v x) (fit : v+1<k) :
    2*(2*k*(2*j+1))-3 ≤ x ∧ x < 2*(2*k*(2*j+3))-3 := by
  rw [show 2*k*(2*j+3)=2*k*(2*j+1)+4*k by ring]
  rcases p with ⟨_,e⟩|⟨_,e⟩|⟨z,_,a,e⟩
  · unfold mid at e
    omega
  · unfold mid at e
    omega
  unfold assign mid at a
  split at a <;> omega

theorem witness.unique {m w : ℕ} (p : witness L k j v x) (q : witness L k m w x)
    (fit : v+1<k) (fin : w+1<k) : j=m ∧ v=w := by
  have b := lower_upper p fit
  have c := lower_upper q fin
  have same : j=m := by
    rcases lt_trichotomy j m with l|e|g
    · have := Nat.mul_le_mul_left (2*k) (show 2*j+3 ≤ 2*m+1 by omega)
      omega
    · exact e
    have := Nat.mul_le_mul_left (2*k) (show 2*m+3 ≤ 2*j+1 by omega)
    omega
  subst m
  refine ⟨rfl,?_⟩
  unfold witness mid at p q
  dsimp only at p q
  rcases p with ⟨_,a⟩|⟨_,a⟩|⟨z,_,h,a⟩ <;>
    rcases q with ⟨_,d⟩|⟨_,d⟩|⟨u,_,g,d⟩ <;> try omega
  rw [show u=z by omega] at g
  omega

#print axioms attach
#print axioms witness.real
#print axioms witness.unique

end BCert.Row12.Falling
