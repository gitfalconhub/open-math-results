import JointGraph
import JointSound

/- The two finite computations for triples only need to refute one
   nonempty subset for each surviving triangle. -/
namespace BCert.Seventy

structure Evidence : Prop where
  both : ∃ g, pairCheck g 3360 70 = true
  first : ∃ g, misses g 2400 48 [48,4,3] blockA = true
  second : ∃ g, misses g 120 2 [2,1] blockB = true

variable {i j k : ℕ} {S : Set ℕ}

theorem joint_rule (proof : Evidence) (pi : 0 < i) (lt : i < j) (hj : j ≤ 70) :
    Good (members [48*j,48*i,24,4,3]) ↔ (i,j) ∈ pairs := by
  obtain ⟨_,h⟩ := proof.both
  exact checked_pair h pi lt hj

def HasSeed (S : Set ℕ) : Prop :=
  3 ∈ S ∧ 4 ∈ S ∧ 24 ∈ S

theorem inside {xs : List ℕ} (good : Good S)
    (h : ∀ u ∈ xs, u ∈ S) : Good (members xs) := by
  intro L law U ne sub
  exact good L law U ne (fun _ hu => h _ (sub hu))

theorem extra (good : Good S) (base : HasSeed S) {x : ℕ} (px : 0 < x) (m : x ∈ S)
    (away : x ∉ anchors) : ∃ i ∈ labels, x=48*i := by
  have z := filter good (k:=1) (n:=x) (by decide) base.1 base.2.1 base.2.2 px (by simpa using m)
  simp only [anchors,Finset.mem_insert,Finset.mem_singleton] at away
  unfold Allowed at z
  exact ⟨x/48,label_iff.mpr (by omega),by omega⟩

theorem linked (proof : Evidence) (good : Good S) (base : HasSeed S)
    (pi : 0 < i) (ij : i < j) (hj : j ≤ 70) (a : 48*i ∈ S) (b : 48*j ∈ S) :
    (i,j) ∈ pairs := by
  apply (joint_rule proof pi ij hj).mp
  exact inside good (by simp [a,b,base.1,base.2.1,base.2.2])

theorem no_three (proof : Evidence) (good : Good S) (base : HasSeed S)
    (pi : 0 < i) (ij : i < j) (jk : j < k) (hk : k ≤ 70)
    (a : 48*i ∈ S) (b : 48*j ∈ S) (c : 48*k ∈ S) : False := by
  have f := linked proof good base pi ij (by omega) a b
  have g := linked proof good base pi (ij.trans jk) hk a c
  have h := linked proof good base (pi.trans ij) jk hk b c
  obtain ⟨rfl,t⟩ := triangle pi ij jk hk f g h
  rcases t with t|t
  · obtain ⟨_,cert⟩ := proof.first
    have y : 48 ∈ S := a
    apply veto cert t (by simp;omega)
    exact inside good (by simp [base.1,base.2.1,y,b,c])
  obtain ⟨_,cert⟩ := proof.second
  have nd : [2*k,2*j,2,1].Nodup := by simp;omega
  apply veto cert t nd
  apply (scaled_members (k:=24) (by decide) nd).mp
  have y : 48 ∈ S := a
  simp only [List.map_cons,List.map_nil,←Nat.mul_assoc]
  change Good (members [48*k,48*j,48,24])
  exact inside good (by simp [base.2.2,y,b,c])

/-- A pair of extra vertices already exhausts all possibilities. -/
theorem full (proof : Evidence) (pos : ∀ x ∈ S, 0 < x) (good : Good S) (base : HasSeed S)
    (hi : i ∈ labels) (hj : j ∈ labels) (ij : i < j)
    (a : 48*i ∈ S) (b : 48*j ∈ S) : S = ↑(twoMore (i,j)) := by
  obtain ⟨pi,mi⟩ := label_iff.mp hi
  obtain ⟨pj,mj⟩ := label_iff.mp hj
  apply Set.Subset.antisymm
  · intro x hx
    by_cases m : x ∈ anchors
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)
    obtain ⟨k,hk,rfl⟩ := extra good base (pos x hx) hx m
    obtain ⟨pk,mk⟩ := label_iff.mp hk
    rcases lt_trichotomy k i with l|e|l
    · exact (no_three proof good base pk l ij mj hx a b).elim
    · subst k
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases lt_trichotomy k j with r|e|r
    · exact (no_three proof good base pi l r mj a hx b).elim
    · subst k
      exact Finset.mem_insert_self _ _
    exact (no_three proof good base pi ij r mk a b hx).elim
  intro x hx
  simp only [twoMore,oneMore,anchors,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact b
  · exact a
  · exact base.2.2
  · exact base.2.1
  exact base.1

#print axioms joint_rule
#print axioms no_three
#print axioms full
end BCert.Seventy
