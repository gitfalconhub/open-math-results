import RayGap

namespace BCert.EvenRay
variable {a b T c x y : ℕ} {V W : ℕ → Prop}

private theorem add_full (h : x ≡ y [MOD 2*a]) : x+2*a ≡ y [MOD 2*a] := by
  change (x+2*a)%(2*a)=y%(2*a)
  rw [Nat.add_mod_right]
  exact h

private theorem lift_ge (le : y≤x) (con : x ≡ y [MOD a]) :
    x ≡ y [MOD 2*a] ∨ x+a ≡ y [MOD 2*a] := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp con.symm
  have e : x=y+a*k := by rw [←hk,Nat.add_sub_of_le le]
  by_cases even : k%2=0
  · left
    rw [show x = y+2*a*(k/2) by
      calc
        x = y+a*k := e
        _ = y+a*(2*(k/2)) := congrArg (fun z => y+a*z) (by omega)
        _ = _ := by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  right
  rw [show x+a = y+2*a*(k/2+1) by
    calc
      x+a = y+a*(k+1) := by rw [e];ring
      _ = y+a*(2*(k/2+1)) := congrArg (fun z => y+a*z) (by omega)
      _ = _ := by ring]
  exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

private theorem lift_column (con : x ≡ y [MOD a]) :
    x ≡ y [MOD 2*a] ∨ x+a ≡ y [MOD 2*a] := by
  rcases le_total y x with le|le
  · exact lift_ge le con
  rcases lift_ge le con.symm with e|e
  · exact Or.inl e.symm
  right
  have g := e.symm.add_right a
  rw [show y+a+a=y+2*a by omega] at g
  exact g.trans (add_full Nat.ModEq.rfl)

private theorem lift_bad (forced : Forced a c T V) (hx : T≤x)
    (con : x ≡ c [MOD a]) (bad : Bad a V x) :
    ∃ u, x≤u ∧ u≤x+a ∧ u ≡ c [MOD 2*a] ∧ Bad a V u := by
  rcases lift_column con with e|e
  · exact ⟨x,le_rfl,by omega,e,bad⟩
  refine ⟨x+a,by omega,le_rfl,e,?_⟩
  unfold Bad
  rw [forced _ (by omega) (add_full e),forced _ (by omega) e,
    Nat.add_sub_cancel,show x+a+2*a-a=x+2*a by omega]
  intro contra
  exact bad (not_iff_not.mp contra)

private theorem switch (hc : Clock a T W) (odd : b%2=1)
    (some : ∃ n≥T, W n) (ban : ∀ n≥T, W n → ¬W (n+a)) :
    ∃ t≥T, W t ∧ ¬W (t+b) := by
  classical
  by_contra no
  obtain ⟨n,hn,yes⟩ := some
  have run (k : ℕ) : W (n+b*k) := by
    induction k with
    | zero => simpa using yes
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact Classical.byContradiction fun neg => no ⟨n+b*k,by omega,ih,neg⟩
  have last : n+b*a = n+a+2*a*(b/2) := by
    calc
      n+b*a = n+(2*(b/2)+1)*a := congrArg (fun z => n+z*a) (by omega)
      _ = _ := by ring
  have y := run a
  rw [last,repeatPeriod (P:=W) hc (n+a) (by omega) (b/2)] at y
  exact ban n hn yes y

private theorem column (pa : 0<a) (pb : 0<b) (cop : a.Coprime b) (x c : ℕ) :
    ∃ k<a, c+b*k ≡ x [MOD a] := by
  obtain ⟨z,zx,zc⟩ := Nat.chineseRemainder cop x c
  let t := z+a*b*c
  have h : t ≡ z [MOD a*b] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have big : c≤t := by
    have aux := Nat.mul_le_mul_right c (show 1≤a*b from Nat.mul_pos pa pb)
    rw [Nat.one_mul] at aux
    exact le_trans aux (Nat.le_add_left _ _)
  have eq := ((h.of_mul_left a).trans zc).symm
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' big).mp eq
  refine ⟨j%a,Nat.mod_lt _ pa,?_⟩
  have e : c+b*j=t := by rw [←hj,Nat.add_sub_of_le big]
  have f := ((Nat.mod_modEq j a).mul_left b).add_left c
  rw [e] at f
  exact f.trans ((h.of_mul_right _).trans zx)

private theorem find_forced (h : Law a b T V W) (clock : Clock a T W) (odd : b%2=1)
    (some : ∃ n≥T, W n) (ban : ∀ n≥T, W n → ¬W (n+a)) :
    ∃ c, Forced a c (T+b) V := by
  obtain ⟨t,ht,yes,no⟩ := switch clock odd some ban
  refine ⟨t+b,?_⟩
  intro n hn eq
  have nW : ¬ W n := fun v => no ((clock.congr (by omega) (by omega) eq).mp v)
  have eq' : n-b ≡ t [MOD 2*a] := by
    apply Nat.ModEq.add_right_cancel' b
    rwa [Nat.sub_add_cancel (by omega)]
  have prev : W (n-b) := (clock.congr (by omega) ht eq').mpr yes
  have nV : ¬V (n-b) := fun v => ((h _ (by omega)).mp v).1.1 prev
  rw [h _ (by omega), and_iff_right (And.intro nW nV)]

/-- Uniform tail step. Only the child mask's nonemptiness and avoidance
    of distance a are needed in addition to its period. -/
theorem climb (h : Law a b T V W) (clock : Clock a T W)
    (pa : 0<a) (pb : 1<b) (cop : a.Coprime b) (odd : b%2=1) (hb : b≤T)
    (some : ∃ n≥T, W n) (ban : ∀ n≥T, W n → ¬W (n+a)) :
    Clock a (T+2*a*(a+b)) V := by
  intro z hz
  by_contra bad
  obtain ⟨c,forced⟩ := find_forced h clock odd some ban
  obtain ⟨k,hk,ec⟩ := column pa (by omega) cop z c
  have budget : (a+b)*k+(a+b)*a+(a+b) ≤ 2*a*(a+b) := by
    calc
      _ = (a+b)*(k+a+1) := by ring
      _ ≤ (a+b)*(2*a) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _
  obtain ⟨y,by',lo,_,ey⟩ := h.walk clock hb k (by omega : T+a+(a+b)*k ≤ z) bad
  have cy : y ≡ c [MOD a] := Nat.ModEq.add_right_cancel' (b*k) (ey.trans ec.symm)
  obtain ⟨x,bx,lx,hx,ex⟩ := h.walk clock hb a (by omega : T+a+(a+b)*a ≤ y) by'
  have cx : x ≡ c [MOD a] := Nat.add_mul_modulus_modEq_iff.mp (ex.trans cy)
  obtain ⟨u,lu,hu,eu,bu⟩ := lift_bad forced (by omega : T+b≤x) cx bx
  obtain ⟨v,lv,_,ev,bv⟩ := lift_bad forced (by omega : T+b≤y) cy by'
  have gap := Nat.mul_lt_mul_of_pos_right pb pa
  rw [Nat.one_mul] at gap
  have late : Law a b (T+b) V W := fun n hn => h n (by omega)
  exact late.once forced (by omega) (by omega) eu ev bu bv

#print axioms climb
end BCert.EvenRay

