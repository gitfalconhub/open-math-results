import CopyPower
import CopyEscape

/- The same prime works at every normalized scale in the conclusion.
   The supporting good set T may change with the normalization index. -/
namespace BCert.Copies
open Residues
variable {S A : Set ℕ} {x g h : ℕ → ℕ} {k r p : ℕ}

def CompatibleScales (A : Set ℕ) (p d : ℕ) : Prop :=
  ∃ T : Set ℕ, Good T ∧ T.Infinite ∧ d ∈ Occurs A T ∧
    ∀ n m : ℕ, ∃ v > m, v ∈ Occurs A T ∧ d.Coprime v ∧ p^n ∣ v

theorem normalize (good : Good S) (pk : 0 < k) (a : k ∈ A)
    (F : Frame (Occurs A S) x g h) (acc : Accumulates p g) (i : ℕ) :
    CompatibleScales A p (h i) := by
  let T := {v | g i * v ∈ S}
  have many (n m : ℕ) :
      ∃ v > m, v ∈ Occurs A T ∧ (h i).Coprime v ∧ p^n ∣ v := by
    obtain ⟨N,H⟩ := acc i n
    let j := N + g i*m+i+1
    have lt : i < j := by unfold j;omega
    let v := (g j/g i) * h j
    have eq : g i*v = x j := by
      unfold v
      rw [← Nat.mul_assoc,Nat.mul_div_cancel' (F.tower lt),F.split]
    have big : m < v := by
      have le : j ≤ x j := F.grows.id_le j
      suffices g i*m < g i*v from Nat.lt_of_mul_lt_mul_left this
      rw [eq]
      exact lt_of_lt_of_le (by unfold j;omega) le
    refine ⟨v,big,⟨by omega,?_⟩,F.quot lt,?_⟩
    · intro t ht
      change g i*(v*t) ∈ S
      rw [←Nat.mul_assoc,eq]
      exact (F.inside j).2 t ht
    have dv := H j (by unfold j;omega)
    rw [Nat.mul_comm] at dv
    apply dvd_mul_of_dvd_left
    exact (Nat.mul_dvd_mul_iff_left (F.gp i)).mp (by
      rwa [Nat.mul_div_cancel' (F.tower lt)])
  refine ⟨T,pull good (F.gp i),infinite_of_scales a pk ?_,⟨F.hp i,?_⟩,many⟩
  · intro b
    obtain ⟨v,lt,hv,_⟩ := many 0 b
    exact ⟨v,hv,lt⟩
  intro t ht
  change g i*(h i*t) ∈ S
  rw [←Nat.mul_assoc,F.split]
  exact (F.inside i).2 t ht

def Options (r p : ℕ) : Prop := p=2 ∨ (p=3 ∧ 3 ∣ r)

/-- Infinitely many full copies force a single recurrent prime and
    arbitrarily large, mutually coprime normalized scales. -/
theorem sequence (trapped : Stops A) (good : Good S) (inf : (Occurs A S).Infinite)
    (pk : 0 < k) (pr : 0 < r) (even : r%2=0) (small : r ∣ 12)
    (a : k ∈ A) (b : k*r ∈ A) (B : ℕ → ℕ) :
    ∃ p x g h, Options r p ∧ Frame (Occurs A S) x g h ∧ Separated B x h ∧
      Accumulates p g ∧ (∀ i j, i < j → (h i).Coprime (h j)) ∧
      ∀ i, CompatibleScales A p (h i) := by
  obtain ⟨x,g,h,F,sep,_,H,_⟩ := tower trapped good inf pk pr even small a b B
  rcases recurring F small H with acc|⟨dv,acc⟩
  · exact ⟨2,x,g,h,Or.inl rfl,F,sep,acc,fun _ _ lt => F.free lt,normalize good pk a F acc⟩
  exact ⟨3,x,g,h,Or.inr ⟨rfl,dv⟩,F,sep,acc,fun _ _ lt => F.free lt,normalize good pk a F acc⟩

theorem rough_scales (trapped : Stops A) (good : Good S) (inf : (Occurs A S).Infinite)
    (pk : 0 < k) (pr : 0 < r) (even : r%2=0) (small : r ∣ 12)
    (a : k ∈ A) (b : k*r ∈ A) :
    ∃ p, Options r p ∧ ∀ B : ℕ, ∃ d > B, Rough B d ∧ CompatibleScales A p d := by
  obtain ⟨p,x,g,h,P,F,sep,_,_,H⟩ := sequence trapped good inf pk pr even small a b id
  refine ⟨p,P,?_⟩
  intro B
  obtain ⟨N,m⟩ := F.clean B
  have z := m N le_rfl
  exact ⟨h N,lt_of_not_ge (fun le => z _ (sep.1 N).1 le dvd_rfl),z,H N⟩

#print axioms normalize
#print axioms sequence
#print axioms rough_scales
end BCert.Copies
