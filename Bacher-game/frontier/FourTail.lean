import Rigidity

namespace BCert.FourTail

variable {V W : ℕ → Prop} {b r s t : ℕ} {p : Prop}

def On (V : ℕ → Prop) (r : ℕ) (p : Prop) : Prop :=
  ∃ m, ∀ n ≥ m, n%8 = r%8 → (V n ↔ p)

def Row (b : ℕ) (V W : ℕ → Prop) : Prop :=
  ∀ n > b+4, V n ↔ ¬W n ∧ ¬V (n-4) ∧ ¬V (n-b)

theorem On.eq (h : On V r p) (e : r%8=s%8) : On V s p := by
  obtain ⟨m,h⟩ := h
  exact ⟨m,fun n hn en => h n hn (en.trans e.symm)⟩

theorem Row.ban (row : Row b V W) (hr : On W r True) : On V r False := by
  obtain ⟨m,h⟩ := hr
  refine ⟨m+b+5,fun n hn en => iff_false_intro ?_⟩
  exact fun hv => ((row n (by omega)).mp hv).1 ((h n (by omega) en).mpr trivial)

theorem Row.block (row : Row b V W) (hr : On V r True) (e : (r+b)%8=s%8) :
    On V s False := by
  obtain ⟨m,h⟩ := hr
  refine ⟨m+b+5,fun n hn en => iff_false_intro ?_⟩
  exact fun hv => ((row n (by omega)).mp hv).2.2
    ((h (n-b) (by omega) (by omega)).mpr trivial)

theorem Row.fill (row : Row b V W) (hr : On W r False) (hs : On V s False)
    (ht : On V t False) (es : (s+4)%8=r%8) (et : (t+b)%8=r%8) :
    On V r True := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,hj⟩ := hs
  obtain ⟨k,hk⟩ := ht
  refine ⟨i+j+k+b+5,fun n hn en => iff_true_intro ?_⟩
  exact (row n (by omega)).mpr ⟨(hi n (by omega) en).mp,
      (hj (n-4) (by omega) (by omega)).mp, (hk (n-b) (by omega) (by omega)).mp⟩

/-- If a column has only the four-step input, its true bits persist under
    addition of eight. Hence both halves of that column stabilize. -/
theorem Row.stable (row : Row b V W) (hr : On W r False)
    (hs : On V s False) (es : (s+b)%8=r%8) :
    (On V r True ∧ On V (r+4) False) ∨ (On V r False ∧ On V (r+4) True) := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,hj⟩ := hs
  let M := i+j+b+5
  have main (n : ℕ) (hn : n≥M) (en : n%8=r%8) : V n ↔ ¬V (n-4) := by
    unfold M at hn
    rw [row n (by omega),hi n (by omega) en,hj (n-b) (by omega) (by omega)]
    simp
  by_cases ex : ∃ n ≥ M, n%8=r%8 ∧ V n
  · obtain ⟨n,hn,en,vn⟩ := ex
    have run (k : ℕ) : V (n+8*k) := by
      induction k with
      | zero => simpa using vn
      | succ k ih =>
        apply (main _ (by omega) (by omega)).mpr
        rw [show n+8*(k+1)-4=n+8*k+4 by omega]
        intro h
        have bd : b+4<n+8*k+4 := by unfold M at hn; omega
        exact ((row _ bd).mp h).2.1 (by simpa using ih)
    have all (x : ℕ) (hx : n≤x) (he : x%8=r%8) : V x := by
      rw [show x=n+8*((x-n)/8) by omega]
      exact run _
    refine .inl ⟨⟨n,fun x hx he => iff_true_intro (all x hx he)⟩,
      ⟨n+4,fun x hx he => iff_false_intro ?_⟩⟩
    simpa using ((main (x+4) (by omega) (by omega)).mp (all _ (by omega) (by omega)))
  · refine .inr ⟨⟨M,fun x hx he => iff_false_intro
      (fun v => ex ⟨x,hx,he,v⟩)⟩,⟨M,fun x hx he => iff_true_intro ?_⟩⟩
    by_contra h
    exact ex ⟨x+4,by omega,by omega,
      (main _ (by omega) (by omega)).mpr (by simpa using h)⟩

end BCert.FourTail
