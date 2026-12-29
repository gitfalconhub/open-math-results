import SecondInputs

/-! Relate the four bands to the physical quotient gates and lags. -/
namespace BCert.Row12.SecondStrip
open Triangle
variable {L : Set Pos} {N q i a z : ℕ}

theorem frame (big : 1000 ≤ N) (h : area q a z = true) :
    2 ≤ N-a ∧ N-a < q*N+z-40 ∧ 1 ≤ z ∧
    (q*N+z-40)/(N-a) = q ∧
    (q=1 ∨ 2*(N-a) ≤ q*N+z-40) := by
  unfold area at h
  rw [decide_eq_true_eq] at h
  obtain ⟨l,u,r,s,lo,hi,b,d⟩ := h
  have e : q*N+z-40 = (N-a)*q+(q*a+z-40) := by
    rw [Nat.sub_mul,Nat.mul_comm a,Nat.mul_comm N]
    have t := Nat.mul_le_mul_left q (show a ≤ N by omega)
    omega
  have tu := Nat.mul_le_mul u s
  have x : (q*N+z-40)/(N-a) = q := by
    rw [e,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have y : q=1 ∨ 2*(N-a) ≤ q*N+z-40 := by
    by_cases o : q=1
    · exact .inl o
    right
    have t := Nat.mul_le_mul_left (N-a) (show 2 ≤ q by omega)
    rw [Nat.mul_comm 2]
    omega
  refine ⟨by omega,?_,lo,x,y⟩
  rcases y with k|k
  · subst q
    have := d rfl
    rw [Nat.one_mul]
    omega
  omega

theorem transfer (L : Set Pos) (big : 1000 ≤ N) (h : area q a z = true) :
    E L (q*N+z-40-(N-a)) (N-a) ↔ lag (cells L N) q a z := by
  unfold area at h
  rw [decide_eq_true_eq] at h
  obtain ⟨l,u,r,s,lo,hi,b,d⟩ := h
  unfold lag
  split
  · rename_i x
    subst q
    have := d rfl
    rw [Nat.one_mul,show N+z-40-(N-a)=a+z-40 by omega]
    exact Iff.rfl
  rename_i x
  have n := Nat.mul_le_mul_right N (show 2 ≤ q by omega)
  rw [E,flipP,show q*N+z-40-(N-a)=(q-1)*N+(z+a)-40 by
    rw [Nat.sub_mul,Nat.one_mul]
    omega]
  exact Iff.rfl

theorem normal (law : IsPSet L) (big : 1000 ≤ N) (h : area q a z = true) :
    (cells L N).E q a z ↔ ¬(cells L N).E q (a+1) z ∧
      ¬(cells L N).E q a (z-1) ∧ ¬(cells L N).H q a (z-1) ∧
      ¬lag (cells L N) q a z := by
  obtain ⟨hi,hj,w,_⟩ := frame big h
  have r := edgeE law hi hj
  rw [transfer L big h,show N-a-1=N-(a+1) by omega,
      show q*N+z-40-1=q*N+(z-1)-40 by omega] at r
  exact r.trans (and_congr_right fun _ => and_congr_right fun _ => and_comm)

theorem oddGate (law : IsPSet L) (big : 1000 ≤ N)
    (h : (area q a z && q%2==1) = true) :
    (cells L N).H q a z ↔ ¬(cells L N).D q (a+1) z ∧
      ¬(cells L N).H q (a+1) z ∧ ¬(cells L N).H q a (z-1) ∧
      ¬(cells L N).E q a z := by
  obtain ⟨d,e⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hi,hj,w,f,_⟩ := frame (N:=N) big d
  have r := edgeH law hi hj.le
  rw [f,eq_of_beq e,show N-a-1=N-(a+1) by omega,
      show q*N+z-40-1=q*N+(z-1)-40 by omega,eq_self,true_and] at r
  exact r

theorem evenGate (law : IsPSet L) (big : 1000 ≤ N)
    (h : (area q a z && q%2==0) = true) :
    ¬(cells L N).H q a z := by
  obtain ⟨d,e⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hi,hj,_,f,_⟩ := frame big d
  intro m
  have r := ((edgeH law hi hj.le).mp m).1
  rw [f,eq_of_beq e] at r
  contradiction

#print axioms frame
#print axioms transfer
#print axioms normal
#print axioms oddGate
#print axioms evenGate

end BCert.Row12.SecondStrip
