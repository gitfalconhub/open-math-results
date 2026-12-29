import DropRecover

/-!
A terminal drop must either survive from the cut or have a permitted
late recovery. Keep possible terminal sites and greedily pack them
at mutual distance at least two. This improves both the time-union
bound and the count obtained by adding surviving and recovered drops.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Early Progression Finset
open BCert.Window (Word changes)
open BCert.Second.Gap (unit)
open scoped Classical
variable {L : Set Pos} {k j a n r s t u v : ℕ}

/-- Eligibility is read using the initial sample and the preceding row. -/
def eligible (L : Set Pos) (k t u r : ℕ) :=
  survivor L k t u r ∨ ∃ j v, recovers L k t u r j v

def pick (p : ℕ → Prop) (a : ℕ) : ℕ → Prop
  | 0 => p a
  | s+1 => p (a+s+1) ∧ ¬pick p a s

noncomputable def packed (p : ℕ → Prop) (a n : ℕ) :=
  (Ico a (a+n)).filter (fun r => pick p a (r-a))

theorem chosen {p : ℕ → Prop} (h : r ∈ packed p a n) :
    r ∈ Ico a (a+n) ∧ p r ∧ r+1 ∉ packed p a n := by
  obtain ⟨b,z⟩ := mem_filter.mp h
  have lo := mem_Ico.mp b
  refine ⟨b,?_,?_⟩
  · cases e : r-a with
    | zero =>
      rw [e,pick] at z
      rwa [show r=a by omega]
    | succ s =>
      rw [e,pick] at z
      rw [show r=a+s+1 by omega]
      exact z.1
  intro next
  have nx := (mem_filter.mp next).2
  rw [show r+1-a=r-a+1 by omega,pick] at nx
  exact nx.2 z

theorem cover {p : ℕ → Prop} (f : r ∈ Ico a (a+n)) (g : p r) :
    ∃ s ∈ packed p a n, s ≤ r ∧ r ≤ s+1 := by
  have b := mem_Ico.mp f
  by_cases h : pick p a (r-a)
  · exact ⟨r,mem_filter.mpr ⟨f,h⟩,le_rfl,by omega⟩
  have pos : a < r := by
    by_contra e
    rw [show r=a by omega,Nat.sub_self,pick] at h
    exact h ((by omega : r=a) ▸ g)
  refine ⟨r-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega,by omega⟩
  rw [show r-a=(r-1-a)+1 by omega,pick] at h
  exact Classical.byContradiction (fun no => h ⟨by rwa [show a+(r-1-a)+1=r by omega],no⟩)

/-- Greedy packing is exact for arbitrary nonadjacent eligible subsets. -/
theorem maximal {p : ℕ → Prop} {d : Finset ℕ}
    (h : ∀ r ∈ d, r ∈ Ico a (a+n) ∧ p r ∧ r+1 ∉ d) :
    d.card ≤ (packed p a n).card := by
  apply inject (w:=fun r => r ∈ d)
  intro r f
  obtain ⟨b,v,q⟩ := h r f
  exact ⟨⟨f,q⟩,cover b v⟩

theorem terminal (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (hr : 1 ≤ r) (fit : r+1 < k) (h : edge (Travel.sample L k u) r) :
    eligible L k t u r := by
  rcases classify law hk ht le hr fit h with ⟨p,_⟩|⟨j,v,e,_⟩
  · exact .inl p
  exact .inr ⟨j,v,e⟩

theorem packed_count (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+n < k) :
    (downs (Travel.sample L k u) a n).card ≤
      (packed (eligible L k t u) a n).card := by
  apply maximal
  intro r h
  obtain ⟨b,d⟩ := mem_filter.mp h
  have z := mem_Ico.mp b
  exact ⟨b,terminal law hk ht le (by omega) (by omega) d,
    fun p => d.2 (mem_filter.mp p).2.1⟩

noncomputable def survivors (L : Set Pos) (k t u a n : ℕ) :=
  (downs (Travel.sample L k t) a n).filter (fun r => cut L k t u r = t)

noncomputable def lateKeys (L : Set Pos) (k t u a n : ℕ) :=
  (Ico (a-1) (a+n)).filter fun v => ∃ r ∈ Ico a (a+n), ∃ j, recovers L k t u r j v

/-- Even a projected key at a surviving old site counts only once. -/
theorem packed_union (L : Set Pos) (k t u a n : ℕ) :
    (packed (eligible L k t u) a n).card ≤
      (survivors L k t u a n ∪ lateKeys L k t u a n).card := by
  apply inject (w:=fun r => r ∈ packed (eligible L k t u) a n)
  intro r h
  obtain ⟨b,q,separate⟩ := chosen h
  refine ⟨⟨h,separate⟩,?_⟩
  rcases q with ⟨d,f⟩|⟨j,v,p⟩
  · exact ⟨r,mem_union.mpr (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨b,d⟩,f⟩)),le_rfl,by omega⟩
  obtain ⟨_,lo,hi⟩ := issued_key p.2.2.2.2
  have z := mem_Ico.mp b
  exact ⟨v,mem_union.mpr (.inr (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨by omega,by omega⟩,r,b,j,p⟩)),lo,hi⟩

theorem late_subset (L : Set Pos) (k t u a n : ℕ) :
    lateKeys L k t u a n ⊆ keys L k t u a n := by
  intro v h
  obtain ⟨b,r,_,j,p⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨b,j,p.1,p.2.1,(issued_key p.2.2.2.2).1⟩

theorem no_larger (L : Set Pos) (k t u a n : ℕ) :
    (packed (eligible L k t u) a n).card ≤
      (downs (Travel.sample L k t) a n).card + (keys L k t u a n).card := by
  have x := packed_union L k t u a n
  have y := card_union_le (survivors L k t u a n) (lateKeys L k t u a n)
  have z : (survivors L k t u a n).card ≤ (downs (Travel.sample L k t) a n).card :=
    card_le_card (filter_subset _ _)
  exact x.trans (y.trans (Nat.add_le_add z (card_le_card (late_subset L k t u a n))))

theorem packed_variation (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+n < k) :
    let w := Travel.sample L k u
    changes w a n + unit (w a) ≤
    2*(packed (eligible L k t u) a n).card + unit (w (a+n)) := by
  dsimp only
  rw [count_down]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (packed_count law hk ht le ha fit)) le_rfl

theorem packed_physical (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ horizon k)
    (ha : 1 ≤ a) (fit : a+n < k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      2*(packed (eligible L k t (horizon k)) a n).card + 1 := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  have h := packed_variation law hk ht le ha fit
  have right : unit (Travel.sample L k (horizon k) (a+n)) ≤ 1 := by
    unfold unit
    split <;> omega
  dsimp only at h
  omega

#print axioms maximal
#print axioms packed_count
#print axioms packed_union
#print axioms no_larger
#print axioms packed_variation
#print axioms packed_physical
end BCert.Row12.Falling
