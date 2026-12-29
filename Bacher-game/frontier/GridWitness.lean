import OpenGame
import GridCorrect
import GridData

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! A small interval where the second preceding mixed row is essential. -/
open Row12 Row12.Warm GridProof

variable {L : Set Pos}

theorem sample_cell (law : IsPSet L) {x y : Nat} (hx : 0<x) (hn : x<117)
    (hy : 0<y) (hm : y<640) :
    P L x y ↔ table12.testBit (640*x+y)=true := by
  have h := (correct law (by decide) match1 match11 match12 hn hm).2.2
  rw [value,GridProof.swap,GridProof.put,if_neg (by omega),GridProof.put,
    if_neg (by omega)] at h
  exact h

theorem sample (law : IsPSet L) :
    E L 58 309 ∧
    ¬E L 58 310 ∧
    ¬E L 58 311 ∧
    E L 58 312 ∧
    ¬E L 58 313 ∧
    ¬E L 58 314 ∧
    E L 58 315 ∧
    ¬H L 58 308 ∧
    ¬H L 58 309 ∧
    ¬H L 58 310 ∧
    ¬H L 58 311 ∧
    ¬H L 58 312 ∧
    ¬H L 58 313 ∧
    ¬H L 58 314 ∧
    ¬H L 58 315 ∧
    ¬H L 57 309 ∧
    H L 57 310 ∧
    ¬H L 57 311 ∧
    H L 57 312 ∧
    ¬H L 57 313 ∧
    ¬H L 56 309 ∧
    ¬H L 56 310 ∧
    H L 56 311 ∧
    ¬H L 56 312 ∧
    H L 56 313 := by
  unfold E H
  simp (disch := decide) only [sample_cell law]
  decide +kernel

theorem necessary (law : IsPSet L) :
    (∀ j, j≤3 → openAt 58 (309+j)) ∧
    total (OpenGaps.count (E L 58)) 309 4 = 2 ∧
    total (pulses (H L 58)) 308 6 = 0 ∧
    total (pulses (H L 57)) 309 3 = 0 ∧
    total (signal (field L) 58) 309 3 = 1 ∧
    changes (fun j => E L 58 (310+2*j)) 0 2 = 2 := by
  refine ⟨fun j _ => ?_,?_⟩
  · unfold openAt
    omega
  obtain ⟨E58_309,E58_310,E58_311,E58_312,E58_313,E58_314,E58_315,H58_308,H58_309,H58_310,H58_311,H58_312,H58_313,H58_314,H58_315,H57_309,H57_310,H57_311,H57_312,H57_313,H56_309,H56_310,H56_311,H56_312,H56_313⟩ := sample law
  norm_num [changes,delta,total,OpenGaps.count,gap,left,right,pulses,signal,above,
    strike,field,Window.Runs.bit,E58_309,E58_310,E58_311,E58_312,E58_313,E58_314,E58_315,H58_308,H58_309,H58_310,H58_311,H58_312,H58_313,H58_314,H58_315,H57_309,H57_310,H57_311,H57_312,H57_313,H56_309,H56_310,H56_311,H56_312,H56_313]

#print axioms sample_cell
#print axioms necessary
end
end BCert.OpenGaps
