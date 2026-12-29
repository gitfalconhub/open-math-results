import SecondSwitch

/-! One more paid change must occur strictly after observation two
if the final left segment is as prescribed by the progression test. -/
namespace BCert.Row12.SecondStrip
open Travel BCert.Row12.Warm Early Progression Ends LeftCertificate
variable {L : Set Pos} {k j a n r c : ℕ}

theorem after_sample (law : IsPSet L) (hk : 5 ≤ k) (hc : 2 ≤ c) (fit : c+horizon k < k)
    (start : 1 ≤ j) (stop : j ≤ horizon k)
    (initial : ¬Hollow (Travel.sample L k j) c)
    (last : Hollow (Probe L 1 k) c) : ∃ n r, j ≤ n ∧ Turning L k c n r := by
  have fin : Hollow (Travel.sample L k (horizon k)) c := by
    unfold Hollow
    rw [quick law hk (by omega),quick law hk (by omega),quick law hk (by omega)]
    exact last
  obtain ⟨n,a,b,z,g⟩ := last_bad (w:=fun t => Hollow (Travel.sample L k t) c)
    initial stop fin
  have h := g (n+1) (by omega) (by omega)
  have pay (t : ℕ) (l : c ≤ t+1) (u : t ≤ c+1) (ev : event (Travel.sample L k) n t) :
      ∃ n r, j ≤ n ∧ Turning L k c n r :=
    ⟨n,t,a,by omega,b,l,u,z,g,ev,event_mark law (by omega) (by omega) (by omega) ev⟩
  by_cases left : Travel.sample L k n (c-1)
  · by_cases right : Travel.sample L k n (c+1)
    · have bit : Travel.sample L k n c :=
        Classical.byContradiction fun off => z ⟨left,off,right⟩
      exact pay c (by omega) (by omega) (.inr ⟨h.1,h.2.1,bit,right⟩)
    exact pay (c+1) (by omega) (by omega) (.inl ⟨h.2.2,right⟩)
  exact pay (c-1) (by omega) (by omega) (.inl ⟨h.1,left⟩)


def Late (L : Set Pos) (k : ℕ) :=
  ∃ c ∈ [9,11,13], ∃ n r u s, 2 ≤ n ∧ ChangeWitness L k c n r u s

theorem paid (law : IsPSet L) (align : 465585120 ∣ k+1)
    (fin : ∀ r, 8 ≤ r → r ≤ 14 → (Probe L 1 k r ↔ r%2=0)) :
    Late L k := by
  have h := Nat.le_of_dvd (by omega : 0 < k+1) align
  have big : 5 ≤ k := by omega
  obtain ⟨c,mem,absent⟩ := late_hole law align
  have idx := mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at idx
  have final : Hollow (Probe L 1 k) c :=
    ⟨(fin (c-1) (by omega) (by omega)).mpr (by omega),
      fun b => (by omega : ¬c%2=0) ((fin c (by omega) (by omega)).mp b),
      (fin (c+1) (by omega) (by omega)).mpr (by omega)⟩
  obtain ⟨n,r,hn,p⟩ := after_sample law big (by omega)
    (by unfold horizon;omega) (by decide) (by unfold horizon;omega) absent final
  obtain ⟨u,s,w⟩ := p.witness big
  exact ⟨c,mem,n,r,u,s,hn,w⟩

theorem align19 (h : Aligned k 19) : 465585120 ∣ k+1 := by
  have h0 := h 16 (by decide) (by decide)
  have h1 := h 9 (by decide) (by decide)
  have h2 := h 5 (by decide) (by decide)
  have h3 := h 7 (by decide) (by decide)
  have h4 := h 11 (by decide) (by decide)
  have h5 := h 13 (by decide) (by decide)
  have h6 := h 17 (by decide) (by decide)
  have h7 := h 19 (by decide) (by decide)
  have := (Nat.lcm_dvd h0 (Nat.lcm_dvd h1 (Nat.lcm_dvd h2 (Nat.lcm_dvd h3 (Nat.lcm_dvd h4 (Nat.lcm_dvd h5 (Nat.lcm_dvd h6 h7)))))))
  rwa [show (Nat.lcm (2*16) (Nat.lcm (2*9) (Nat.lcm (2*5) (Nat.lcm (2*7) (Nat.lcm (2*11) (Nat.lcm (2*13) (Nat.lcm (2*17) (2*19))))))))=465585120 by decide] at this

theorem required (law : IsPSet L) (h : Aligned k 19)
    (w : Twin L k 19) : Three L k ∧ TwoCreations L k ∧ Late L k := by
  have a := align19 h
  have b : Aligned k 9 := fun r p l => h r p (by omega)
  have g : Twin L k 9 :=
    ⟨fun r p l => w.1 r p (by omega),fun r p l => w.2 r p (by omega)⟩
  exact ⟨switches law a (fun r p l => w.1 r p (by omega)),
    twin_cost law b g,paid law a (fun r p l => w.1 r (by omega) (by omega))⟩

theorem required_course (law : IsPSet L) (none : ¬Family) (b : ℕ) :
    ∃ q : Course, (∀ k, q.has k → b < k ∧ 465585120 ∣ k+1 ∧
      Three L k ∧ TwoCreations L k ∧ Late L k) ∧
      ∀ u : ℕ, ∃ k>u, q.has k ∧ k.Prime := by
  obtain ⟨q,h,r⟩ := primeRows law none 19 b
  refine ⟨q,?_,fun u => (r u).1⟩
  intro k hk
  obtain ⟨big,al,w⟩ := h k hk
  exact ⟨by omega,align19 al,required law al w⟩

theorem family_of_late (law : IsPSet L) (b : ℕ)
    (absent : ∀ k, b < k → k.Prime → 465585120 ∣ k+1 →
      Three L k → TwoCreations L k → ¬Late L k) : Family := by
  by_contra none
  obtain ⟨q,h,r⟩ := required_course law none b
  obtain ⟨k,_,hk,pr⟩ := r b
  obtain ⟨big,d,p,o,l⟩ := h k hk
  exact absent k big pr d p o l

#print axioms after_sample
#print axioms paid
#print axioms align19
#print axioms required
#print axioms required_course
#print axioms family_of_late

end BCert.Row12.SecondStrip
