import BlockModes
import GateModes
import ArcModes

namespace BCert.Box
open Finset
noncomputable section
variable {L : ℕ}

theorem Modes.coordinates {R : ℤ → ℤ → Prop} {f : Test} (m : Modes R f)
    (i j : Fin L) {Q : (Fin L → ℤ) → Prop}
    (ok : ∀ a b, R a b → Q (monoAt i a + monoAt j b)) :
    Waves Q (fun z => f (z i) (z j)) := by
  induction m with
  | zero => exact .zero
  | @atom a b h =>
    refine (Waves.atom (ok a b h)).eqOn ?_
    intro z hz
    rw [character_add _ _ z hz, character_mono,character_mono]
  | add _ _ u v => exact .add u v
  | scale c _ ih => exact .scale c ih
  | eqOn _ e ih => exact .eqOn ih (fun z hz => e _ _ (hz i) (hz j))

def LocalMode (s : Finset (Fin L)) (a : Fin L → ℤ) :=
  Changed a ∧ ∀ i, i ∉ s → a i=0

theorem LocalMode.grow {s u : Finset (Fin L)} (sub : s ⊆ u) {a : Fin L → ℤ}
    (x : LocalMode s a) : LocalMode u a :=
  ⟨x.1,fun i h => x.2 i (fun v => h (sub v))⟩

def oriented (pos : Bool) (z : ℂ) : ℝ := if pos then z.im else -z.im

def digitGate (v : Fin L → Bool) (n : ℕ) (i : Fin L) (z : Fin L → ℂ) :=
  smooth n (oriented (v i) (z i))

theorem one_coordinate (v : Fin L → Bool) (n : ℕ) (i : Fin L) :
    Waves (LocalMode {i}) (fun z => (↑(digitGate v n i z) : ℂ)) := by
  have e : Waves (LocalMode {i}) (fun z => firstGate n (z i) (z i)) := by
    apply (gate_spectrum n).coordinates
    intro a b h
    obtain ⟨u,rfl⟩ := h
    refine ⟨⟨i,?_⟩,?_⟩
    · simp only [Pi.add_apply,monoAt,if_true]
      omega
    intro j hj
    simp only [mem_singleton] at hj
    simp [monoAt,hj]
  by_cases q : v i = true
  · simpa only [digitGate,oriented,q,if_true,firstGate] using e
  refine (Waves.scale (-1) e).eqOn ?_
  intro z _
  simp [digitGate,oriented,q,firstGate,smooth_odd]

theorem coord_boundary (n : ℕ) {i j : Fin L} (ne : i≠j) :
    Waves Changed (fun z => (↑(boundary n (z i)) : ℂ)) := by
  apply (edge_spectrum n).coordinates i j
  intro a b h
  rcases h with ha|hb
  · exact ⟨i,by simp [monoAt,ne,ha]⟩
  exact ⟨j,by simp [monoAt,Ne.symm ne,hb]⟩

theorem boundary_sum (n : ℕ) (hl : 2 ≤ L) :
    Waves (L:=L) Changed (fun z => (↑(∑ i, boundary n (z i)) : ℂ)) := by
  have inc (i : Fin L) : Waves Changed (fun z => (↑(boundary n (z i)) : ℂ)) := by
    by_cases q : i.val=0
    · exact coord_boundary (j:=⟨1,by omega⟩) n (by intro h;have t:=congrArg Fin.val h;simp at t;omega)
    exact coord_boundary (j:=⟨0,by omega⟩) n (by intro h;exact q (congrArg Fin.val h))
  simp only [Complex.ofReal_sum]
  exact Waves.sum univ (fun i z => (↑(boundary n (z i)) : ℂ)) (fun i _ => inc i)

#print axioms one_coordinate
#print axioms boundary_sum
end
end BCert.Box
