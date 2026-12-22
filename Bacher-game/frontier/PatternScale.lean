import PatternUniform
import ScaleBlock

/- The exact rules transfer to additions on any common grid. A set
   being screened by these rules may itself contain off-grid members. -/
namespace BCert.Single.Sixteen
variable {d h a p n : ℕ} {S T : Set ℕ}

def dilate (d : ℕ) (S : Set ℕ) : Set ℕ := (d * ·) '' S

theorem scaled_good (hd : 0 < d) : Good (dilate d S) ↔ Good S := by
  constructor
  · intro g
    exact subset_good (pull g hd) (fun x hx => ⟨x,hx,rfl⟩)
  intro g L law U ne sub
  let V := U.image (· / d)
  have inside (z : ℕ) (hz : z ∈ U) : z/d ∈ S ∧ d*(z/d)=z := by
    obtain ⟨x,hx,e⟩ := sub hz
    rw [←e,Nat.mul_div_cancel_left _ hd]
    exact ⟨hx,rfl⟩
  have m : (V : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (inside z hz).1
  let f : ℕ ↪ ℕ := ⟨(d * ·),fun _ _ h => Nat.mul_left_cancel hd h⟩
  have same : V.map f = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      change d*(t/d) ∈ U
      rwa [(inside _ ht).2]
    intro hz
    exact Finset.mem_map.mpr ⟨z/d,Finset.mem_image.mpr ⟨z,hz,rfl⟩,(inside _ hz).2⟩
  have hit := g L law V (ne.image _) m
  rw [←same]
  exact (BacherScaling.scale_iff hd law V.val).mpr hit

theorem scaled_choice (hd : 0 < d) :
    ChoiceAt (dilate d S) (d*n) ↔ ChoiceAt S n := by
  have old : d*n ∈ dilate d S ↔ n ∈ S := by
    constructor
    · rintro ⟨v,m,eq⟩
      rwa [←Nat.mul_left_cancel hd eq]
    exact fun h => ⟨n,h,rfl⟩
  have inc : insert (d*n) (dilate d S) = dilate d (insert n S) := by
    unfold dilate
    rw [Set.image_insert_eq]
  have positive : 0 < d*n ↔ 0 < n := by
    refine ⟨fun x => ?_,Nat.mul_pos hd⟩
    by_contra! u
    simp [show n=0 by omega] at x
  rw [ChoiceAt,ChoiceAt,old,inc,scaled_good hd,positive]

def GridCommon (d h a p : ℕ) : Prop :=
  ∀ T : Set ℕ, (∀ x ∈ T, 0 < x ∧ x ≤ h) →
    ∀ n ≥ a, ChoiceAt (dilate d T) (d*n) ↔ ChoiceAt (dilate d T) (d*(n+p))

theorem grid_optimal (hd : 0 < d) (le : h ≤ 16) (ha : 0 < a) (hp : 0 < p) :
    GridCommon d h a p ↔ (optimum h).1 ≤ a ∧ (optimum h).2 ∣ p := by
  rw [←uniform le ha hp]
  simp only [GridCommon,Common,Period,scaled_choice hd]

/-- Test any anchored part of a good set. Only the selected seed must
    have normalized members at most 16. -/
theorem screen (hd : 0 < d) (good : Good S) (w : Within T)
    (sub : ∀ x ∈ T, d*x ∈ S) :
    ∃ e ∈ patterns, T=members e.seed ∧
      ∀ n : ℕ, 0 < n → n ∉ T → d*n ∈ S → e.predicts n=true := by
  have g := pull good hd
  have inc : T ⊆ {x | d*x ∈ S} := fun x hx => sub x hx
  obtain ⟨e,m,h,rule,_⟩ := exact_table (subset_good g inc) w
  refine ⟨e,m,h,?_⟩
  intro n hn out hit
  refine (rule _ hn).mp ⟨hn,out,subset_good g ?_⟩
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl|v
  · exact hit
  exact inc v

#print axioms scaled_good
#print axioms scaled_choice
#print axioms grid_optimal
#print axioms screen
end BCert.Single.Sixteen
