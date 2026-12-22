import SharpSlice

/- A candidate supplies a phase of an output word. Its first b symbols
   describe the b preceding outputs. The remaining symbols have to obey
   the row law under the periodic input at every future time. -/
namespace BCert.SharpGrid

structure Candidate where
  out : Word
  offset : ℕ
  period : ℕ

variable {a b x t s T : ℕ} {u v : Stream} {w : Word} {d : Candidate}

def Candidate.seed (d : Candidate) (b j : ℕ) : Bool :=
  d.out.atPos (d.offset+(b-1-j))

def Candidate.fits (d : Candidate) (a b : ℕ) (w : Word) : Bool :=
  decide (0 < d.period ∧ w.len ∣ d.period ∧ d.out.len ∣ d.period) &&
    (List.range d.period).all fun i =>
      d.out.atPos (d.offset+b+i) ==
        !(w.atPos i || d.out.atPos (d.offset+(b-a)+i) || d.out.atPos (d.offset+i))

theorem Word.reduce {m : ℕ} (h : w.len ∣ m) (r i : ℕ) :
    w.atPos (r+i%m) = w.atPos (r+i) := by
  unfold Word.atPos
  rw [Nat.add_mod,Nat.mod_mod_of_dvd i h,←Nat.add_mod]

theorem Word.shift {m : ℕ} (h : w.len ∣ m) (i : ℕ) :
    w.atPos (m+i) = w.atPos i := by
  unfold Word.atPos
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_mod]

theorem Pattern.later (pat : Pattern u w T) (h : T ≤ s) : Pattern u w s := by
  obtain ⟨r,pat⟩ := pat
  refine ⟨r+(s-T),fun i => ?_⟩
  rw [show s+i=T+(s-T+i) by omega,pat,Nat.add_assoc]

theorem Pattern.align (pat : Pattern u w T) (len : 0 < w.len) :
    ∃ j < w.len, ∀ i, u (T+j+i) = w.atPos i := by
  obtain ⟨r,pat⟩ := pat
  by_cases e : r%w.len=0
  · exact ⟨0,len,fun i => by rw [Nat.add_zero,pat,Word.shift (Nat.dvd_of_mod_eq_zero e)]⟩
  have lt := Nat.mod_lt r len
  refine ⟨w.len-r%w.len,by omega,fun i => ?_⟩
  have dvd : w.len ∣ r+(w.len-r%w.len) := by
    refine ⟨r/w.len+1,?_⟩
    rw [Nat.mul_succ]
    have := Nat.mod_add_div r w.len
    omega
  rw [Nat.add_assoc,pat,←Nat.add_assoc,Word.shift dvd]

private theorem check_all (ok : d.fits a b w = true) (i : ℕ) :
    d.out.atPos (d.offset+b+i) =
      !(w.atPos i || d.out.atPos (d.offset+(b-a)+i) || d.out.atPos (d.offset+i)) := by
  simp only [Candidate.fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq] at ok
  obtain ⟨⟨pos,m,n⟩,h⟩ := ok
  have e := h (i%d.period) (Nat.mod_lt _ pos)
  have r : w.atPos (i%d.period) = w.atPos i := by simpa using Word.reduce m 0 i
  rw [Word.reduce n,r,Word.reduce n,Word.reduce n] at e
  exact e

theorem follows (pa : 0 < a) (ab : a ≤ b) (law : Law a b u v)
    (hs : b < s) (phase : ∀ i, u (s+i) = w.atPos i)
    (hit : ∀ j < b, v (s-1-j) = d.seed b j)
    (ok : d.fits a b w = true) : Pattern v d.out s := by
  have all (i : ℕ) : v (s-b+i) = d.out.atPos (d.offset+i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases low : i < b
      · have eq := hit (b-1-i) (by omega)
        unfold Candidate.seed at eq
        rw [show s-1-(b-1-i)=s-b+i by omega,show b-1-(b-1-i)=i by omega] at eq
        exact eq
      have e := check_all ok (i-b)
      rw [show d.offset+b+(i-b)=d.offset+i by omega,
        show d.offset+(b-a)+(i-b)=d.offset+(i-a) by omega] at e
      rw [law _ (by omega),show s-b+i=s+(i-b) by omega,phase,
        show s+(i-b)-a=s-b+(i-a) by omega,show s+(i-b)-b=s-b+(i-b) by omega,
        ih (i-a) (by omega),ih (i-b) (by omega)]
      exact e.symm
  exact ⟨d.offset+b,fun i => by
    rw [show s+i=s-b+(b+i) by omega,all,Nat.add_assoc]⟩

#print axioms follows
end BCert.SharpGrid
