import PatternMinimum
import StrideBuild

/- All extension outcomes are certified jointly over the relevant
   sublists. Only the smaller internal window is used to fold an index. -/
namespace BCert.Single.Pattern
variable {e : Pattern} {h i j B : ℕ} {g : Stride.Grid} {b : Book}

def atIndex (g : Stride.Grid) (s : List ℕ) (j : ℕ) : Bool :=
  decide (j+1 ∉ s) &&
    (s.sublists.all fun c => ((Stride.read g c).getD 0).testBit j)

def conforms (b : Book) (g : Stride.Grid) (h : ℕ) (e : Pattern) : Bool :=
  decide (e.seed.Nodup ∧ e.start ≤ e.first ∧ e.period ∣ e.width) &&
  (e.seed.all fun n => decide (n ≤ h)) &&
  Stride.certified b g 1 1 h e.first e.width &&
  (e.seed.sublists.all fun c => (Stride.read g c).isSome) &&
  ((List.range (e.first+e.width)).all fun i =>
    atIndex g e.seed i == e.predicts (i+1))

private theorem reduce (e : Pattern) (h i : ℕ) (pp : 0 < e.width)
    (ha : h < e.first) (le : e.start ≤ e.first) (div : e.period ∣ e.width)
    (bd : ∀ n ∈ e.seed, n ≤ h) :
    ∃ j, Stride.Fits h e.first e.width i j ∧
      (i+1 ∉ e.seed ↔ j+1 ∉ e.seed) ∧ e.predicts (i+1)=e.predicts (j+1) := by
  by_cases low : i < e.first
  · exact ⟨i,⟨by omega,0,by simp,Or.inl rfl⟩,Iff.rfl,rfl⟩
  let j := e.first + (i-e.first)%e.width
  let k := (i-e.first)/e.width
  have range : e.first ≤ j := by unfold j;omega
  have lt : j < e.first+e.width := Nat.add_lt_add_left (Nat.mod_lt _ pp) _
  have eq : i=j+e.width*k := by
    unfold j k
    rw [Nat.add_assoc,Nat.mod_add_div]
    omega
  have ne (x : ℕ) (hi : e.first ≤ x) : x+1 ∉ e.seed :=
    fun m => (by have := bd _ m;omega)
  refine ⟨j,⟨lt,k,eq,Or.inr (by omega)⟩,iff_of_true (ne i (by omega)) (ne _ range),?_⟩
  unfold predicts
  rw [if_neg (by omega),if_neg (by omega),eq,Nat.add_right_comm j (e.width*k) 1]
  obtain ⟨u,dv⟩ := dvd_mul_of_dvd_left div k
  rw [dv,Nat.add_mul_mod_self_left]

theorem exact_of_check (hb : valid b B = true) (good : Good (members e.seed))
    (ok : conforms b g h e = true) : e.Exact := by
  simp only [conforms,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨nd,le,dv⟩,bd⟩,table⟩,known⟩,agrees⟩ := ok
  have info := table
  simp only [Stride.certified,Bool.and_eq_true,decide_eq_true_eq] at info
  obtain ⟨L,law⟩ := exists_game
  rintro (_|i) pos
  · omega
  obtain ⟨j,fit,ne,eq⟩ := reduce e h i info.1.2.2.2 info.1.2.1 le dv bd
  rw [eq,←agrees j (List.mem_range.mpr fit.1)]
  simp only [Extends,atIndex,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    and_iff_right pos]
  by_cases fresh : i+1 ∉ e.seed
  · rw [and_iff_right fresh,and_iff_right (ne.mp fresh)]
    rw [extension_tests law _ nd fresh,and_iff_right good]
    have point (c : List ℕ) (m : c ∈ e.seed.sublists) :
        (↑((i+1)::c) : Pos) ∈ L ↔ ((Stride.read g c).getD 0).testBit j=true := by
      cases q : Stride.read g c with
      | none => have z := known c m; simp [q] at z
      | some v =>
        have ans := Stride.sound law hb table _ i j c v rfl fit q
        simpa [Stride.game,Stride.core] using ans
    exact ⟨fun H c m => (point c m).mp (H c m),fun H c m => (point c m).mpr (H c m)⟩
  exact iff_of_false (fun z => fresh z.1) (fun z => fresh (ne.mpr z.1))

#print axioms exact_of_check
end BCert.Single.Pattern
