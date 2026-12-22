import SharpData
import SharpGame
import ElevenLower

/- Combine the row certificates with the rules on actual multisets and
   the two certified off-grid witnesses at scale eleven. -/
namespace BCert.SharpGrid
open FullScale (Period)
variable {L : Set Pos} {k q p h : ℕ}

private theorem fail_flip (n : ℕ) :
    Word.atPos ⟨2,2⟩ (n+1) = !(Word.atPos ⟨2,2⟩ n) := by
  change Nat.testBit 2 ((n+1)%2) = !(Nat.testBit 2 (n%2))
  by_cases he : n%2=0
  · rw [he,show (n+1)%2=1 by omega];rfl
  rw [show n%2=1 by omega,show (n+1)%2=0 by omega];rfl

private theorem base (law : IsPSet L) (hk : 0<k) (r : ℕ) :
    InList (initial L k r) s0 := by
  have seed : ∃ j, initial L k r 1 = Word.atPos ⟨2,2⟩ j := by
    cases e : initial L k r 1 with
    | false => exact ⟨0,rfl⟩
    | true => exact ⟨1,rfl⟩
  obtain ⟨j,e⟩ := seed
  refine ⟨(⟨2,2⟩,1),by simp [s0],j,?_⟩
  intro i
  change initial L k r (1+i) = Word.atPos ⟨2,2⟩ (j+i)
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [Nat.add_succ,Nat.add_succ j,base_flip law hk (by omega),ih,fail_flip]

theorem all_rows (law : IsPSet L) (hk : 0<k) (r : ℕ) :
    InList (V L k r 3 10) s6 := by
  have one := layer1 (first law hk r) (base law hk r)
  have two := layer2 (forward law hk r (by decide) (by decide)) one
  have three := layer3 (forward law hk r (by decide) (by decide)) two
  have four := layer4 (turn law hk r) three
  have seven := layer5 (forward law hk r (by decide) (by decide)) four
  exact layer6 (forward law hk r (by decide) (by decide)) seven

theorem triple_period (law : IsPSet L) (hk : 0<k) {n : ℕ} (high : 232*k≤n) :
    EvenRay.triple L (k*3) (k*10) (n+k*1440) ↔ EvenRay.triple L (k*3) (k*10) n := by
  have hq := (Nat.le_div_iff_mul_le hk).mpr high
  have eq := close (all_rows law hk (n%k)) (n/k) hq
  have h := (Bool.eq_iff_iff.mp eq)
  rw [v_iff,v_iff,Nat.mul_add, Nat.add_right_comm, Nat.div_add_mod] at h
  exact h

theorem all_subsets (hk : 0<k) {n : ℕ} (high : 232*k≤n) :
    Good (members [n+k*1440,k*10,k*3]) ↔ Good (members [n,k*10,k*3]) := by
  obtain ⟨L,law⟩ := exists_game
  have g : k*3 < k*10 := by omega
  have p10 := PairWindow.shift_pair law (by omega : 0<k*10) (by omega : 0<n) 72
  have p3 := PairWindow.shift_pair law (by omega : 0<k*3) (by omega : 0<n) 240
  rw [show 2*(k*10)*72=k*1440 by ring] at p10
  rw [show 2*(k*3)*240=k*1440 by ring] at p3
  rw [Tests.three law g (by omega),Tests.three law g (by omega),p10,p3,
    triple_period law hk high]

theorem every (hk : 0<k) : Period k 3 10 (k*1440) :=
  ⟨232*k,fun _ hn => all_subsets hk hn⟩

theorem multiply (hk : 0<k) (j : ℕ) : Period k 3 10 (k*1440*j) := by
  refine ⟨232*k,?_⟩
  intro n hn
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,all_subsets hk (by omega : 232*k≤n+k*1440*j)]
    exact ih

theorem optimal (p : ℕ) : (∀ k>0, Period k 3 10 (k*p)) ↔ 1440 ∣ p := by
  refine ⟨Eleven.necessary,?_⟩
  rintro ⟨j,rfl⟩ k hk
  rw [←Nat.mul_assoc]
  exact multiply hk j

theorem sharp (hh : 0<h) (p : ℕ) : Period (h*11) 3 10 p ↔ h*15840 ∣ p := by
  refine ⟨Eleven.multiples_eleven hh,?_⟩
  rintro ⟨j,rfl⟩
  rw [show h*15840=h*11*1440 by omega]
  exact multiply (Nat.mul_pos hh (by decide)) j

#print axioms all_rows
#print axioms triple_period
#print axioms all_subsets
#print axioms every
#print axioms optimal
#print axioms sharp
end BCert.SharpGrid
