import RayGame

/- A sum-period transfer and an occupied-column version of the discrepancy
   argument. Both are statements about the recurrence alone. -/
namespace BCert.EvenRay
variable {u v T a b n : ℕ} {V W : ℕ → Prop}

def Repeats (p T : ℕ) (V : ℕ → Prop) := ∀ t ≥ T, V (t+p) ↔ V t

/-- If the mask repeats by the sum of the delays, the entire row inherits
    that period after just the larger delay. -/
theorem sum_period (h : Law u v T V W) (old : Repeats (u+v) T W) :
    Repeats (u+v) (T+max u v) V := by
  have up (t : ℕ) (ht : T ≤ t) (p : V t) : V (t+(u+v)) := by
    apply (h _ (by omega)).mpr
    refine ⟨⟨fun w => ((h t ht).mp p).1.1 ((old t ht).mp w),?_⟩,?_⟩
    · rw [show t+(u+v)-v=t+u by omega]
      exact h.excludes ht p
    · rw [show t+(u+v)-u=t+v by omega]
      intro q
      exact ((h (t+v) (by omega)).mp q).1.2 (by simpa using p)
  intro t ht
  refine ⟨fun p => (h t (by omega)).mpr ?_,up t (by omega)⟩
  have options := (h (t+(u+v)) (by omega)).mp p
  refine ⟨⟨fun w => options.1.1 ((old t (by omega)).mpr w),fun q => options.1.2 ?_⟩,
    fun q => options.2 ?_⟩
  · rw [show t+(u+v)-v=t-v+(u+v) by omega]
    exact up _ (by omega) q
  · rw [show t+(u+v)-u=t-u+(u+v) by omega]
    exact up _ (by omega) q

private theorem visit (pa : 0<a) (cop : a.Coprime b) (n c : ℕ) :
    ∃ k<a, c+b*k ≡ n [MOD a] := by
  let f : Fin a → Fin a := fun j => ⟨(c+b*j.val)%a,Nat.mod_lt _ pa⟩
  have inj : Function.Injective f := by
    intro i j e
    have eq : c+b*i.val ≡ c+b*j.val [MOD a] := congrArg Fin.val e
    have r : i.val ≡ j.val [MOD a] :=
      Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one (eq.add_left_cancel' _)
    apply Fin.ext
    rwa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at r
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective inj ⟨n%a,Nat.mod_lt _ pa⟩
  exact ⟨k.val,k.isLt,congrArg Fin.val hk⟩

/-- A child that repeats by a itself has a full occupied column. A backward
    chain of discrepancies cannot pass this column even once. -/
theorem occupied (h : Law a b T V W) (old : Repeats a T W) (pa : 0<a) (hb : b≤T)
    (cop : a.Coprime b) (some : ∃ t≥T, W t) :
    Clock a (T+a+(a+b)*a) V := by
  have per : Clock a T W := by
    intro t ht
    rw [show t+2*a=t+a+a by omega,old _ (by omega),old t ht]
  obtain ⟨c,hc,yes⟩ := some
  intro z hz
  by_contra gap
  obtain ⟨k,hk,e⟩ := visit pa cop z c
  have budget := Nat.mul_le_mul_left (a+b) hk.le
  obtain ⟨x,bad,lo,_,eq⟩ := h.walk per hb k (by omega : T+a+(a+b)*k ≤ z) gap
  have hx : T ≤ x := by omega
  have align : x ≡ c [MOD a] := Nat.ModEq.add_right_cancel' (b*k) (eq.trans e.symm)
  have go (i j : ℕ) (hi : T ≤ i) (le : i ≤ j) (con : i ≡ j [MOD a]) : W j ↔ W i := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp con
    have s := repeatPeriod (P:=W) old i hi k
    rwa [←hk,Nat.add_sub_of_le le] at s
  have here : W x := by
    rcases le_total c x with le|le
    · exact (go _ _ hc le align.symm).mpr yes
    · exact (go _ _ hx le align).mp yes
  exact bad (iff_of_false
    (fun v => ((h _ (by omega)).mp v).1.1 ((per x hx).mpr here))
    (fun v => ((h _ hx).mp v).1.1 here))

#print axioms sum_period
#print axioms occupied
end BCert.EvenRay
