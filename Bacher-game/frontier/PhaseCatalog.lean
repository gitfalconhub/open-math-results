import PhaseExact
import JointFinal

/- The two small dilations admit no new residue class. Hence the
   original classification, including maximality, scales exactly. -/
namespace BCert.Phase
open Seventy
variable {S T : Set ℕ} {d n : ℕ} {u v : Finset ℕ}

def FamilyAt (d : ℕ) (S : Set ℕ) : Prop :=
  Good S ∧ Copy S d ∧ ∀ x ∈ S, 0 < x

def MaxAt (d : ℕ) (S : Set ℕ) : Prop :=
  FamilyAt d S ∧ ∀ T : Set ℕ, S ⊆ T → Good T → (∀ x ∈ T, 0 < x) → T=S

def times (d : ℕ) (u : Finset ℕ) : Set ℕ := (d * ·) '' (u : Set ℕ)

theorem restriction (hd : 0 < d) (le : d ≤ 4) (f : FamilyAt d S) (hit : n ∈ S) :
    (∃ m, n=d*m ∧ Allowed m) ∨ (d=4 ∧ n%1152=3) := by
  apply (classify hd le (f.2.2 n hit)).mp
  exact inside (xs := [n,d*24,d*4,d*3]) f.1
    (by simp [hit,f.2.1.1,f.2.1.2.1,f.2.1.2.2])

private theorem listed (hd : 0 < d) (le : d ≤ 3) (f : FamilyAt d S) :
    ∃ u ∈ catalog, S=times d u := by
  obtain ⟨u,m,t,_⟩ := multiples f.1 f.2.2 hd f.2.1
  refine ⟨u,m,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rcases restriction hd (by omega) f hx with ⟨v,e,_⟩|⟨d4,_⟩
    · exact ⟨v,by rw [←t];show d*v ∈ S; rwa [←e],e.symm⟩
    omega
  rintro _ ⟨v,hv,rfl⟩
  rw [←t] at hv
  exact hv

theorem preserves (hd : 0 < d) : times d u ⊆ times d v ↔ u ⊆ v := by
  constructor
  · intro inc x hx
    obtain ⟨y,hy,e⟩ := inc ⟨x,hx,rfl⟩
    exact Nat.mul_left_cancel hd e ▸ (show y ∈ v from hy)
  rintro inc _ ⟨x,hx,rfl⟩
  exact ⟨x,inc hx,rfl⟩

theorem realizes (hd : 0 < d) (m : u ∈ catalog) : FamilyAt d (times d u) := by
  obtain ⟨g,c,p⟩ := (exact_catalog (u : Set ℕ)).mpr ⟨u,m,rfl⟩
  refine ⟨?_,⟨⟨3,c.1,rfl⟩,⟨4,c.2.1,rfl⟩,⟨24,c.2.2,rfl⟩⟩,?_⟩
  · have h : Good (members u.toList) := by
      have eq : members u.toList = (u : Set ℕ) := by ext; simp [members]
      rwa [eq]
    have eq : times d u = members (u.toList.map (d * ·)) := by
      ext; simp [times,members]
    rw [eq]
    exact (scaled_members hd u.nodup_toList).mpr h
  rintro _ ⟨x,hx,rfl⟩
  exact Nat.mul_pos hd (p _ hx)

theorem catalog_at (hd : 0 < d) (le : d ≤ 3) :
    FamilyAt d S ↔ ∃ u ∈ catalog, S=times d u := by
  refine ⟨listed hd le,?_⟩
  rintro ⟨u,m,rfl⟩
  exact realizes hd m

theorem maximal_at (hd : 0 < d) (le : d ≤ 3) :
    MaxAt d S ↔ ∃ u ∈ terminals, S=times d u := by
  rw [sizes.2.2.2.2.2]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨u,m,rfl⟩ := listed hd le f
    refine ⟨u,Finset.mem_filter.mpr ⟨m,?_⟩,rfl⟩
    intro v hv inc
    have a := realizes hd hv
    have eq := h _ ((preserves hd).mpr inc) a.1 a.2.2
    exact Finset.Subset.antisymm ((preserves hd).mp eq.subset) inc
  rintro ⟨u,hu,rfl⟩
  obtain ⟨m,maxi⟩ := Finset.mem_filter.mp hu
  have f := realizes hd m
  refine ⟨f,?_⟩
  intro T inc good pos
  have a : FamilyAt d T := ⟨good,⟨inc f.2.1.1,inc f.2.1.2.1,inc f.2.1.2.2⟩,pos⟩
  obtain ⟨v,k,rfl⟩ := listed hd le a
  rw [maxi v k ((preserves hd).mp inc)]

#print axioms restriction
#print axioms preserves
#print axioms realizes
#print axioms catalog_at
#print axioms maximal_at
end BCert.Phase
