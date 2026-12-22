import StrideWindow

/- The finite bit check and endpoint agreement imply exact answers
   on the entire arithmetic progression of varying heaps. -/
namespace BCert.Stride
variable {d r h a p i j z B : ℕ} {b : Book} {g : Grid}
  {c : List ℕ} {L : Set Pos}

private theorem prefix_ok (law : IsPSet L) (hb : valid b B = true)
    (ok : peek b ((d*i+r)::core d c) = some (z.testBit i)) :
    game d r i c ∈ L ↔ z.testBit i = true := by
  unfold peek at ok
  cases e : norm ((d*i+r)::core d c) with
  | nil => simp [e] at ok
  | cons x xs =>
    rw [e] at ok
    exact BCert.sound law hb _ x xs _ (by rw [← e,norm_ok];rfl) ok

theorem sound (law : IsPSet L) (hb : valid b B = true)
    (ok : certified b g d r h a p = true) (s : Pos) :
    ∀ (i j : ℕ) (c : List ℕ) (z : ℕ), game d r i c = s →
    Fits h a p i j → read g c = some z → (s ∈ L ↔ z.testBit j=true) := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨pd,ha,hp,_⟩,all⟩ := ok
  induction s using WellFounded.induction (measure (fun t : Pos => t.sum)).wf with
  | h s ih =>
    rintro i j c z rfl m hit
    have chk : rowOK b g d r h a p c z = true :=
      all (c,z) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
    simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at chk
    obtain ⟨⟨⟨⟨bounds,edgesOK⟩,seed⟩,table⟩,ends⟩ := chk
    obtain ⟨l,t,eq,top,case',bit⟩ := prepare hp ha m ends
    rw [bit]
    by_cases short : l ≤ h
    · have zero : t=0 := case'.resolve_right (by omega)
      have e : i=l := by simpa [zero] using eq
      rw [e]
      exact prefix_ok law hb (seed l (List.mem_range.mpr (by omega)))
    have big : h < i := by omega
    have legal := moves (r:=r) pd bounds big edgesOK
    have test := Packed.high_ok (y:=l) table (fun k v => (bounds k v).2)
      (by omega) (by omega)
    apply step law (edges c) (fun e => game d r (i-e.2) e.1) (Packed.sample (read g) l)
      legal test
    intro e he u hu
    have dec := decreases ((legal _).mpr ⟨e,he,rfl⟩)
    have lo := edge_le bounds he
    have fits : Fits h a p (i-e.2) (l-e.2) :=
      ⟨by omega,t,by omega,by omega⟩
    unfold Packed.sample at hu
    cases hv : read g e.1 with
    | none => simp [hv] at hu
    | some v =>
      simp only [hv,Option.map_some,Option.some.injEq] at hu
      rw [←hu]
      exact ih _ dec _ _ _ _ rfl fits hv

/-- Every index has a representative below a+p. A divisor of p is
    preserved by the reduction. -/
theorem representative (h a : ℕ) {q : ℕ} (pp : 0 < p) (qp : q ∣ p)
    (qi : q ∣ i) (low : h < i) (small : h < a) :
    ∃ j < a+p, h < j ∧ q ∣ j ∧ Fits h a p i j := by
  by_cases lo : i < a
  · exact ⟨i,by omega,low,qi,by omega,0,by simp,Or.inl rfl⟩
  let j := a + (i-a)%p
  let t := (i-a)/p
  have lt : j < a+p := Nat.add_lt_add_left (Nat.mod_lt _ pp) _
  have eq : i = j + p*t := by
    unfold j t
    rw [Nat.add_assoc,Nat.mod_add_div]
    omega
  have dv : q ∣ j := by
    rw [eq] at qi
    have v := Nat.dvd_sub qi (dvd_mul_of_dvd_left qp t)
    rwa [Nat.add_sub_cancel] at v
  exact ⟨j,lt,by unfold j;omega,dv,lt,t,eq,Or.inr (by unfold j;omega)⟩

#print axioms sound
#print axioms representative
end BCert.Stride
