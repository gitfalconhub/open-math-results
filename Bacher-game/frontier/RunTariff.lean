import PulseBound

/-! Generic counting on a finite interval. Each new run beyond the
first pays at a marked site. We retain the last mark when adding a
run, so a separation rule for successive marks suffices. -/
namespace BCert.Advance.Fast
open BCert.Window BCert.Window.Runs Classical
variable {v f : Word} {a n : Nat} {cost : Nat → Nat}

def markedBetween (v f : Word) (a n : Nat) :=
  ∀ r t, a≤r → r<t → t≤a+n → v r → v t → ¬v (t-1) →
    ∃ j, r+2≤j ∧ j<t ∧ f j

def growsAt (v f : Word) (cost : Nat → Nat) (a : Nat) :=
  ∀ j t r, a+2≤j → f j → f t → j<r → r+2≤t → v r → cost j+4≤cost t

theorem lastMark (pay : markedBetween v f a n)
    (start : ∀ j, a+2≤j → f j → 2≤cost j) (jump : growsAt v f cost a)
    (someRun : 1≤runCount v a n) :
    ∃ r, a≤r ∧ r≤a+n ∧ v r ∧ (runCount v a n=1 ∨
      ∃ j, a+2≤j ∧ j<r ∧ f j ∧ 4*runCount v a n ≤ cost j+6) := by
  induction n with
  | zero =>
    by_cases h : v a
    · exact ⟨a,Nat.le_refl _,Nat.le_refl _,h,.inl (by simp [runCount,bit,h,total])⟩
    simp [runCount,bit,h,total] at someRun
  | succ n ih =>
    have prev : markedBetween v f a n :=
      fun r t x y z => pay r t x y (by omega)
    have eq : runCount v a (n+1) = runCount v a n + rising v (a+n) := by
      unfold runCount;rw [total,Nat.add_assoc]
    by_cases h : ¬v (a+n) ∧ v (a+n+1)
    · have add : rising v (a+n)=1 := by simp only [rising,bit,if_pos h]
      refine ⟨a+n+1,by omega,by omega,h.2,?_⟩
      by_cases e : runCount v a n=0
      · exact .inl (by omega)
      obtain ⟨r,x,y,on,z⟩ := ih prev (by omega)
      obtain ⟨t,u,w,k⟩ := pay r (a+n+1) x (by omega) (by omega) on h.2 (by simpa using h.1)
      right
      refine ⟨t,by omega,w,k,?_⟩
      rcases z with before | ⟨j,lo,lt,fj,up⟩
      · have := start _ (by omega) k;omega
      have := jump j t r lo fj k lt u on
      omega
    have zero : rising v (a+n)=0 := by simp only [rising,bit,if_neg h]
    rw [eq,zero,Nat.add_zero] at someRun ⊢
    obtain ⟨r,x,y,on,z⟩ := ih prev someRun
    exact ⟨r,x,by omega,on,z⟩

theorem tariff (pay : markedBetween v f a n)
    (start : ∀ j, a+2≤j → f j → 2≤cost j) (jump : growsAt v f cost a)
    (limit : Nat) (bound : ∀ j, a+2≤j → j<a+n → f j → cost j≤limit) :
    4*runCount v a n ≤ limit+6 := by
  by_cases has : 1≤runCount v a n
  · obtain ⟨r,_,e,_,z⟩ := lastMark pay start jump has
    rcases z with h|⟨j,x,y,fj,k⟩
    · omega
    have := bound _ x (by omega) fj
    omega
  omega

theorem fourRate (pay : markedBetween v f a n)
    (sep : ∀ j t r, f j → f t → j<r → r+2≤t → v r → j+4≤t) :
    4*runCount v a n ≤ n+5 := by
  by_cases has : 1≤runCount v a n
  · have jump : growsAt v f (fun j => j-a) a := by
      intro j t r lo l h x y z
      have := sep j t r l h x y z
      dsimp;omega
    obtain ⟨r,_,e,_,z⟩ := lastMark pay (by intro u lo _;omega) jump has
    rcases z with h|⟨j,x,y,_,k⟩ <;> omega
  omega

#print axioms lastMark
#print axioms tariff
#print axioms fourRate
end BCert.Advance.Fast
