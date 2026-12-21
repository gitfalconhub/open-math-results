import PulseData

namespace BCert.Pulse
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def fifth (m b : ℕ) : Code5 :=
  (if m=5 then fifth5 else fifth37).getD b ⟨0,0,0⟩

def sixth (m b : ℕ) : ℕ :=
  (if m=1285 then sixth1285 else if m=4681 then sixth4681 else
    if m=5397 then sixth5397 else sixth21845).getD b 0

private theorem table5 :
    ([5,37] : List ℕ).all (fun m =>
      (List.range 32).all fun b => valid5 m b (fifth m b)) = true := by
  decide +kernel

private theorem single6a :
    (List.range 64).all (fun b => verifies 6 16 1285 40 192 b (sixth 1285 b)) = true := by
  decide +kernel

private theorem single6b :
    (List.range 64).all (fun b => verifies 6 16 4681 40 192 b (sixth 4681 b)) = true := by
  decide +kernel

private theorem single6c :
    (List.range 64).all (fun b => verifies 6 16 5397 40 192 b (sixth 5397 b)) = true := by
  decide +kernel

private theorem single6d :
    (List.range 64).all (fun b => verifies 6 16 21845 40 192 b (sixth 21845 b)) = true := by
  decide +kernel

theorem check6 {m : ℕ} (hm : m ∈ bases) (b : ℕ) (hb : b<64) :
    verifies 6 16 m 40 192 b (sixth m b) = true := by
  have res : (List.range 64).all (fun i => verifies 6 16 m 40 192 i (sixth m i)) = true := by
    simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact single6a
    · exact single6b
    · exact single6c
    · exact single6d
  exact List.all_eq_true.mp res b (List.mem_range.mpr hb)

theorem shape5 {m : ℕ} (hm : m=5 ∨ m=37) (f : ℕ → Bool) (H : Drives 5 8 m f) :
    ∃ j, j<16 ∧ ∃ v ∈ bases, ∀ n, f (32+j+n) = v.testBit (n%16) := by
  have inlist : m ∈ ([5,37] : List ℕ) := by simp [hm]
  have hb : pack f 5 < 32 := pack_lt f 5
  have h := List.all_eq_true.mp (List.all_eq_true.mp table5 m inlist) _ (List.mem_range.mpr hb)
  let u := fifth m (pack f 5)
  change valid5 m (pack f 5) u = true at h
  simp only [valid5,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨A,B⟩,C⟩,D⟩ := h
  refine ⟨u.shift,B,u.mask,C,?_⟩
  intro n
  have main := sound (by decide) (by decide) (by decide) f H A
  have U := D (n%16) (List.mem_range.mpr (by omega))
  rw [main]
  unfold read at U ⊢
  rw [if_neg (by omega),show 32+u.shift+n-32=u.shift+n by omega]
  rw [if_neg (by omega),show 32+u.shift+n%16-32=u.shift+n%16 by omega,
      Nat.add_mod_mod] at U
  exact U

theorem step6 {m : ℕ} (hm : m ∈ bases) (f : ℕ → Bool) (H : Drives 6 16 m f)
    {n : ℕ} (hn : 40≤n) : f (n+192) = f n := by
  have U := check6 hm (pack f 6) (pack_lt f 6)
  have main := sound (by decide) (by decide) (by decide) f H U
  rw [main,main,repeats hn]

#print axioms step6
#print axioms shape5
end BCert.Pulse
