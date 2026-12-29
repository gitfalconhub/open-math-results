import LeftSixCourse

/-! Transfer the six simultaneous label conditions into the
existing two-row progression without changing the first four tests. -/
namespace BCert.Row12.Neighbors.Six
open Progression
variable {L : Set Pos} {x N n : ℕ}

structure Center (L : Set Pos) (x N : ℕ) : Prop where
  big : 3*N+100 < x
  divides (j : ℕ) : 0<j → j≤6*(N+13) → 2*j ∣ x+1
  third : ¬Hit L 3 20 x
  fourth : ¬Hit L 4 15 x
  fifth : ¬Hit L 5 12 x
  sixth : ¬Hit L 6 10 x

theorem Center.six (c : Center L x N) : 6 ∣ x+1 :=
  c.divides 3 (by decide) (by omega)

theorem Center.align (c : Center L x N) : Align (30*x+29) N := by
  refine ⟨by have := c.big;omega,?_⟩
  intro j pos hi
  rw [show 30*x+29+1=30*(x+1) by omega]
  exact dvd_mul_of_dvd_right (c.divides _ pos (by omega)) _

def start (m cut : ℕ) (hm : 0 < m) (even : 2 ∣ m) : Curve :=
  ⟨m,m-1,cut,hm,even,fun g b lab => Nat.Coprime.symm (unit_pred (by
    rw [plus lab,Nat.sub_add_cancel hm]
    exact dvd_mul_left m b))⟩

theorem sixLine (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ s : Curve, ∀ x, s.has x → Center L x N := by
  let m := 2*(6*(N+13)).factorial
  let i := start m (3*N+100) (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (dvd_mul_right _ _)
  obtain ⟨u,ui,u6⟩ := empty law none i (by unfold label;decide : label 6 10)
  obtain ⟨v,vu,v5⟩ := empty law none u (by unfold label;decide : label 5 12)
  obtain ⟨w,wv,w4⟩ := empty law none v (by unfold label;decide : label 4 15)
  obtain ⟨s,sw,s3⟩ := empty law none w (by unfold label;decide : label 3 20)
  refine ⟨s,fun x hx => ?_⟩
  have hw := sw x hx
  have hv := wv x hw
  have hu := vu x hv
  have hi := ui x hu
  refine ⟨hi.1,?_,s3 x hx,w4 x hw,v5 x hv,u6 x hu⟩
  intro j lo fit
  have e : x ≡ m-1 [MOD m] := hi.2
  have f := e.add_right 1
  rw [Nat.sub_add_cancel (show 0 < m from i.pos)] at f
  have h := Nat.modEq_zero_iff_dvd.mp (f.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)))
  exact dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial lo fit)) h

def path (s : Curve) : Path :=
  ⟨30*s.m,30*s.a+29,30*s.a+29+30*s.cut,
    Nat.mul_pos (by decide) s.pos,dvd_mul_of_dvd_left (by decide : 2 ∣ 30) _,
    Nat.Coprime.mul_right (Nat.Coprime.symm (unit_pred (by
      rw [show 30*s.a+29+1=30*(s.a+1) by omega]
      exact dvd_mul_right _ _))) (s.unit 2 30 (by unfold label;decide)),by
      rw [show 2*(30*s.a+29)+1=60*s.a+59 by omega]
      apply Nat.Coprime.mul_right _ (s.unit 1 60 (by unfold label;decide))
      apply Nat.Coprime.symm
      apply unit_pred
      change 30 ∣ 60*s.a+59+1
      rw [show 60*s.a+59+1=30*(2*s.a+2) by omega]
      exact dvd_mul_right _ _⟩

theorem pathHas {s : Curve} (h : (path s).has n) :
    ∃ x, n=30*x+29 ∧ s.has x := by
  have h1 : 30*s.a+29+30*s.cut<n := h.1
  have h2 : n ≡ 30*s.a+29 [MOD 30*s.m] := h.2
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 30*s.a+29≤n)).mp h2.symm
  have shape : n=30*(s.a+s.m*j)+29 := by rw [hj];ring
  exact ⟨s.a+s.m*j,shape,by omega,Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩

theorem allRows (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ t : Path, ∀ n, t.has n → Tracks L (2*n+1) N ∧
      ∃ x, n=30*x+29 ∧ Center L x N := by
  obtain ⟨s,good⟩ := sixLine law none N
  obtain ⟨t,ts,dry⟩ := both law none (path s)
  refine ⟨t,fun n hn => ?_⟩
  obtain ⟨x,shape,hx⟩ := pathHas (ts n hn)
  exact ⟨tracks law (dry n hn) (by rw [shape];exact (good x hx).align),x,shape,good x hx⟩

#print axioms sixLine
#print axioms allRows
end BCert.Row12.Neighbors.Six
