import Slide

/-!
Discrete integration transfers an even-quotient interval down one
difference level. Equivalence here is pointwise up to an even integer.
-/
namespace BCert.Chain.Poly

def jets (F : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, i => F i
  | r+1, i => jets F r i - jets F r (i+1)

def size : ℕ → ℕ
  | 0 => 4
  | r+1 => nextSize (size r)

theorem size_ge (r : ℕ) : 4 ≤ size r := by
  induction r with
  | zero => decide
  | succ r ih => exact size_inc ih

def Same (G F : ℕ → ℚ) := ∀ i, ∃ z : ℤ, G i = F i + 2*z

private def integrate (F G : ℕ → ℚ) (z : ℤ) : ℕ → ℚ
  | 0 => F 0
  | i+1 => integrate F G z i - (G i - 2*z)

private theorem descend {r a b : ℕ} {F G : ℕ → ℚ}
    (same : Same G (jets F (r+1))) (slide : Slide (size (r+1)) G a b) :
    ∃ H l u, a ≤ l ∧ u ≤ b ∧ Same H (jets F r) ∧ Slide (size r) H l u := by
  let t := size r
  have four : 4 ≤ t := size_ge r
  have pt : (0:ℚ) < t := by exact_mod_cast (by omega : 0<t)
  obtain ⟨z,p,lp,hi,seg⟩ := segment four slide
  let H := integrate (jets F r) G z
  have matchH : Same H (jets F r) := by
    intro i
    induction i with
    | zero => exact ⟨0,by simp [H,integrate]⟩
    | succ i ih =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨n,hn⟩ := same i
      rw [jets] at hn
      refine ⟨m-n+z,?_⟩
      change H i - (G i - 2*z) = _
      rw [hm,hn]
      push_cast
      ring
  have step (i : ℕ) (lo : p ≤ i) (last : i < p+2*t*t) :
      1/(2*(t : ℚ)) ≤ H i - H (i+1) ∧ H i - H (i+1) ≤ 1/(t : ℚ) := by
    change _ ≤ H i - (H i - (G i - 2*z)) ∧
      H i - (H i - (G i - 2*z)) ≤ _
    rw [sub_sub_cancel]
    exact seg i lo last
  refine ⟨H,p,p+2*t*t,lp,hi,matchH,by omega,?_,?_⟩
  · have total := (walk (by omega : p ≤ p+2*t*t) step).1
    push_cast at total
    have exactLen : ((p : ℚ)+2*t*t-p)*(1/(2*t)) = (t : ℚ) := by
      field_simp
      ring
    rwa [exactLen] at total
  · intro i lo last
    obtain ⟨lower,upper⟩ := step i lo last
    exact ⟨le_trans (by positivity) lower,upper⟩

theorem cascade {F : ℕ → ℚ} {r a b : ℕ} {G : ℕ → ℚ}
    (same : Same G (jets F r)) (slide : Slide (size r) G a b) :
    ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ z : ℤ, 2*(z : ℚ) ≤ F i ∧ F i < 2*(z : ℚ)+1 := by
  induction r generalizing a b G with
  | zero =>
    obtain ⟨m,p,ap,pb,_,top,prev⟩ := crossing slide (size_ge 0)
      (by norm_num : (0:ℚ)<1/2) (by norm_num)
    have step := (slide.2.2 (p-1) (by omega) (by omega)).2
    rw [show p-1+1=p by omega] at step
    norm_num [size] at step
    obtain ⟨n,h⟩ := same p
    rw [jets] at h
    refine ⟨p,ap.le,pb,m-n,?_⟩
    push_cast
    constructor <;> linarith only [h,step,top,prev]
  | succ r ih =>
    obtain ⟨H,l,u,left,right,matchH,step⟩ := descend same slide
    obtain ⟨i,li,iu,good⟩ := ih matchH step
    exact ⟨i,by omega,by omega,good⟩

theorem reach {F : ℕ → ℚ} {r a b : ℕ}
    (slide : Slide (size r) (jets F r) a b) :
    ∃ i : ℕ, a ≤ i ∧ i ≤ b ∧ ∃ z : ℤ, 2*(z : ℚ) ≤ F i ∧ F i < 2*(z : ℚ)+1 :=
  cascade (fun _ => ⟨0, by simp⟩) slide

#print axioms reach
end BCert.Chain.Poly
