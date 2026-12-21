import RatioInfinite

/- Removing the coprimality condition for the exceptional ratios 6 and 12.
   Only two-heap outcomes are used. -/
namespace PairWindow
variable {e : ℕ}

private structure Stage where
  p : ℕ
  b : ℕ
  pos : 0<p
  unit : p.Coprime 24

/-- Generate a common sequence of increasingly 3-divisible starts.
    At stage j, (p,b) records the previous factors and a single residue
    of e*9^j*u_j modulo p. -/
theorem diagonal_crt (de : e∣24) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ i, 24<u i) ∧ (∀ i, u i ≡ 1 [MOD 24]) ∧
      ∀ i j, i<j → e*(9^(j-i)*u j) ≡ 1 [MOD u i] := by
  have step (i : ℕ) (s : Stage) : ∃ z : ℕ, s.p < z ∧ 24<z ∧ z ≡ 1 [MOD 24] ∧
      e*(9^i*z) ≡ s.b [MOD s.p] := by
    have ce : e.Coprime s.p := Nat.Coprime.of_dvd_left de s.unit.symm
    have c3 := Nat.Coprime.of_dvd_left (by decide : 3∣24) s.unit.symm
    have c9 : Nat.Coprime 9 s.p := c3.mul_left c3
    obtain ⟨a,ha⟩ := get_inverse (ce.mul_left (c9.pow_left i))
    obtain ⟨z,hz,hw⟩ := Nat.chineseRemainder s.unit.symm 1 (a*s.b)
    let t := z + 24*s.p*2
    have big : s.p+24 < t := by have := s.pos; unfold t; omega
    have E : t ≡ z [MOD 24*s.p] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
    refine ⟨t, by omega, by omega, (E.of_mul_right _).trans hz,?_⟩
    rw [←Nat.mul_assoc]
    apply (((E.of_mul_left _).trans hw).mul_left _).trans
    rw [← Nat.mul_assoc]
    simpa using ha.mul_right s.b
  let u := fun i s => Classical.choose (step i s)
  have U (i : ℕ) (s : Stage) : s.p < u i s ∧ 24 < u i s ∧ u i s ≡ 1 [MOD 24] ∧
      e*(9^i*u i s) ≡ s.b [MOD s.p] := Classical.choose_spec (step i s)
  have cg (i : ℕ) (s : Stage) : (u i s).Coprime 24 := (U i s).2.2.1.gcd_eq.trans (Nat.gcd_one_left _)
  have cp (i : ℕ) (s : Stage) (h : s.b.Coprime s.p) : s.p.Coprime (u i s) := by
    have C : Nat.Coprime (e*(9^i*u i s)) s.p := (U i s).2.2.2.gcd_eq.trans h.gcd_eq_one
    exact (Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) C).symm
  let St := {s : Stage // s.b.Coprime s.p}
  have next (i : ℕ) (s : St) : ∃ w : St, w.val.p = s.val.p*u i s.val ∧
      w.val.b ≡ s.val.b [MOD s.val.p] ∧ w.val.b ≡ 9^i [MOD u i s.val] := by
    obtain ⟨b,hp,hu⟩ := Nat.chineseRemainder (cp i s.val s.property) s.val.b (9^i)
    have bp : b.Coprime s.val.p := hp.gcd_eq.trans s.property.gcd_eq_one
    have c3 := Nat.Coprime.of_dvd_left (by decide : 3∣24) (cg i s.val).symm
    have c9 : Nat.Coprime 9 (u i s.val) := c3.mul_left c3
    have bu : b.Coprime (u i s.val) := hu.gcd_eq.trans (c9.pow_left i).gcd_eq_one
    exact ⟨⟨⟨s.val.p*u i s.val,b,Nat.mul_pos s.val.pos (lt_trans s.val.pos (U i s.val).1),
      s.val.unit.mul_left (cg i s.val)⟩,bp.mul_right bu⟩,rfl,hp,hu⟩
  let S : ℕ → St := Nat.rec (motive := fun _ => St)
    ⟨⟨1,1,by decide,by decide⟩,by decide⟩ (fun i s => Classical.choose (next i s))
  let f := fun i => u i (S i).val
  have aux (i : ℕ) : (S (i+1)).val.p = (S i).val.p*f i ∧
      (S (i+1)).val.b ≡ (S i).val.b [MOD (S i).val.p] ∧
      (S (i+1)).val.b ≡ 9^i [MOD f i] := Classical.choose_spec (next i (S i))
  have prev (i j : ℕ) (ij : i<j) : f i ∣ (S j).val.p ∧ (S j).val.b ≡ 9^i [MOD f i] := by
    induction j, ij using Nat.le_induction with
    | base => exact ⟨by rw [(aux i).1]; exact dvd_mul_left _ _, (aux i).2.2⟩
    | succ j _ ih =>
      exact ⟨by rw [(aux j).1];exact dvd_mul_of_dvd_left ih.1 _,
        ((aux j).2.1.of_dvd ih.1).trans ih.2⟩
  refine ⟨f,?_,fun i => (U i (S i).val).2.1,fun i => (U i (S i).val).2.2.1,?_⟩
  · intro i j ij
    exact lt_of_le_of_lt (Nat.le_of_dvd (S j).val.pos (prev i j ij).1) (U j (S j).val).1
  intro i j ij
  obtain ⟨dv,B⟩ := prev i j ij
  have Q : e*(9^j*f j) ≡ 9^i [MOD f i] := ((U j (S j).val).2.2.2.of_dvd dv).trans B
  have c3 := Nat.Coprime.of_dvd_left (by decide : 3∣24) (cg i (S i).val).symm
  have c9 : Nat.Coprime 9 (f i) := c3.mul_left c3
  apply Nat.ModEq.cancel_left_of_coprime (c9.pow_left i).symm.gcd_eq_one
  rw [Nat.mul_one, Nat.mul_left_comm _ e, ←Nat.mul_assoc (9^i), ←pow_add, Nat.add_sub_of_le ij.le]
  exact Q

#print axioms diagonal_crt
end PairWindow
