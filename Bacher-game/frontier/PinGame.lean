import PinWindow

/-!
With a genuine crossed H bit, an initial 1010 block has to spend a key
at time zero. A time-zero projected pulse has a real representative
because the relevant odd row has no crossed D blockers in this range.
-/
namespace BCert.Row12.LeftCertificate.Pin
open Progression Early BCert.Row12.Warm
open BCert.Second (Z)
open BCert.Row12.Falling

variable {L : Set Pos} {k r j v b : ℕ}

/-- Exact location of the single pin. No synchronization with other rows. -/
theorem aligned_pin (law : IsPSet L) (hr : 2≤r)
    (big : (2*r+20)^2 ≤ 2*(k+1)) (dv : 2*(r+2) ∣ k+1)
    (hit : Probe L 1 (r+2) r) : mixed L (2*(k+1)) r 4 4 := by
  let d := r+2
  let i := 2*d
  let y := Travel.slot d (d+1) r
  have hi : 0 < i := by omega
  have he : i%2=0 := by omega
  have base : E L i y := (Travel.sample_final L d r).mpr hit
  have yy : y+i+4=i*(i+4) := by unfold y Travel.slot i d;ring
  have yy' : y+i+4=i*i+4*i := by rw [yy,Nat.mul_add,Nat.mul_comm i 4]
  have ready : T i ≤ y+i := by
    unfold T
    rw [if_neg (by omega),sq]
    omega
  have ev : (y+i)%2=0 := by
    have evenProd : i*i%2=0 := by rw [Nat.mul_mod,he]
    omega
  have q : (y+i)/i=i+3 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul];omega
    rw [show i+3+1=i+4 by omega,Nat.mul_comm]
    omega
  have p := tail law hi ready
  rw [Phase,if_neg (by omega),if_neg (by omega),q] at p
  have first : H L i (y+i) := p.2.1.mpr ⟨by omega,fun h =>
    (p.1.mp h) (by rw [Nat.add_sub_cancel];exact base)⟩
  have far : i*(i+4) ≤ 2*(k+1) := by
    refine le_trans ?_ big
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have div : 2*i ∣ i*(i+4) := ⟨d+2,by unfold i;ring⟩
  have dn : 2*i ∣ 2*(k+1) := Nat.mul_dvd_mul_left 2 dv
  have md : 2*(k+1)-4 ≡ y+i [MOD 2*i] := by
    apply Nat.ModEq.add_right_cancel' 4
    rw [Nat.sub_add_cancel (by omega : 4≤2*(k+1)),yy]
    exact (Nat.modEq_zero_iff_dvd.mpr dn).trans (Nat.modEq_zero_iff_dvd.mpr div).symm
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add (by omega : y+i≤2*(k+1)-4)).mp md.symm
  unfold mixed
  rw [show 2*r-4+4+4=i by omega,ht]
  clear ht
  induction t with
  | zero => simpa using first
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (shifts law hi (by omega : T i ≤ y+i+2*i*t)).2.1.mpr ih

theorem quiet_of_missing (hr : 2≤r) (j : ℕ) (none : ¬key L k 0 (r+j)) :
    quiet (array L (2*(k+1)) r) (2*j) := by
  let y := mid k 0 (r+j)
  have yi : y=2*k+2*(r+j) := by unfold y mid;omega
  simp only [quiet,zed,array]
  rw [show 2*(k+1)-3=2*k-1 by omega,
    show 2*(2*(k+1))+(2*r-4)+2*j=y+2*k by omega,
    show 2*(2*(k+1))+(2*r-4)+(2*j+2)=y+2*k+2 by omega,
    show 2*(k+1)+(2*r-4)+(2*j+3)=y+1 by omega,
    show 2*(k+1)+(2*r-4)+(2*j+1)=y-1 by omega,
    show 2*(k+1)+(2*r-4)+(2*j+2)=y by omega]
  exact ⟨fun a b => none (.inr (.inl ⟨a,b⟩)),fun h =>
    ⟨Classical.byContradiction fun x => none (.inr (.inr ⟨h,.inl x⟩)),
      fun x => none (.inr (.inr ⟨h,.inr x⟩))⟩⟩

theorem first_key (law : IsPSet L) (hr : 2≤r)
    (big : (2*r+20)^2 ≤ 2*(k+1)) (pin : mixed L (2*(k+1)) r 4 4)
    (yes : repeated (Travel.sample L k 1) r 2) :
    ∃ v, r ≤ v ∧ v ≤ r+2 ∧ key L k 0 v := by
  have word : ∀ j, j<4 → (Travel.sample L k 1 (r+j) ↔ j%2=0) := by
    intro j hj
    have e := yes (j/2) (by omega)
    by_cases h : j%2=0
    · have x := e.1
      rw [show r+2*(j/2)=r+j by omega] at x
      exact iff_of_true x h
    have x := e.2
    rw [show r+2*(j/2)+1=r+j by omega] at x
    exact iff_of_false x h
  by_contra no
  have q (j : ℕ) (hj : j≤2) := quiet_of_missing (k:=k) (L:=L) hr j
    (fun z => no ⟨r+j,by omega,by omega,z⟩)
  exact blocked (application law ⟨hr,big,by omega⟩) pin (read hr word)
    (q 0 (by decide)) (q 1 (by decide)) (q 2 (by decide))


theorem nonzero {p : Field} {S : ℕ → ℕ → Prop} (w : Laws p S)
    (z : ℕ) (hz : z ≤ 4) : zed p z ∨ zed p (z+1) ∨ zed p (z+2) := by
  by_contra no
  have d : p.D 4 (z+1) := Classical.byContradiction fun x =>
    no (.inr (.inl (.inl ((w.diagonal 3 (z+1) (by simp [band];omega) (.inl rfl)).mpr
      ⟨x,fun u => no (.inl (.inl u)),fun u => no (.inr (.inl (.inr u)))⟩))))
  have d' : p.D 4 (z+2) := Classical.byContradiction fun x =>
    no (.inr (.inr (.inl ((w.diagonal 3 (z+2) (by simp [band];omega) (.inl rfl)).mpr
      ⟨x,fun u => no (.inr (.inl (.inl u))),fun u => no (.inr (.inr (.inr u)))⟩))))
  exact (w.exclD 4 (z+2) (by simp [band];omega) d').2.1 d

theorem attach_zero (law : IsPSet L) (hr : 2≤r)
    (big : (2*r+20)^2 ≤ 2*(k+1)) (lo : r≤v) (hi : v≤r+2)
    (p : key L k 0 v) : ∃ b, witness L k 0 v b := by
  rcases p with h|⟨_,h⟩|⟨h,w⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨h,rfl⟩)⟩
  let y := mid k 0 v
  have yi : y=2*k+2*v := by unfold y mid;omega
  by_cases x : Z (field L) (2*k-1) y
  · exact ⟨2*y+1,.inr (.inr ⟨y,x,by unfold assign;rw [if_pos h];rfl,rfl⟩)⟩
  have z : ¬Z (field L) (2*k-1) (y-1) := w.resolve_right x
  have e := nonzero (application law (show Window (2*(k+1)) r from ⟨hr,big,by omega⟩))
    (2*(v-r)) (by omega)
  simp only [zed,array] at e
  rw [show 2*(k+1)-3=2*k-1 by omega,
    show 2*(k+1)+(2*r-4)+2*(v-r)=y-2 by omega,
    show 2*(k+1)+(2*r-4)+(2*(v-r)+1)=y-1 by omega,
    show 2*(k+1)+(2*r-4)+(2*(v-r)+2)=y by omega] at e
  have f : Z (field L) (2*k-1) (y-2) := e.resolve_right (fun b => b.elim z x)
  refine ⟨2*(y-2)+1,.inr (.inr ⟨y-2,f,?_,rfl⟩)⟩
  change assign L k (y-2) = y
  rw [assign,show y-2+1=y-1 by omega,if_neg z]
  omega

#print axioms aligned_pin
#print axioms quiet_of_missing
#print axioms first_key
#print axioms nonzero
#print axioms attach_zero
end BCert.Row12.LeftCertificate.Pin
