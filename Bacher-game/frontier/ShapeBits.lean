import QuadMachine

namespace BCert.Fourfold

/-- The eight output bits have one of two shapes, up to cyclic shift. -/
private def mask4 (b : Bool) : Nat := if b then 37 else 5

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem classify :
    ∀ q u v a b c f g h j : Bool, ∃ i : Fin 8, ∃ t : Bool, ∀ k : Fin 8,
    (run (10+(i.val+k.val)%8) ⟨q,u,v,a,b,c,f,g,h,j⟩).j =
      (mask4 t).testBit k.val := by
  decide +kernel

theorem shape_bits (s : Bits) :
    ∃ j : Nat, j < 8 ∧ ∃ m : Nat, (m=5 ∨ m=37) ∧ ∀ k : Nat, k < 8 →
      (run (10+(j+k)%8) s).j = m.testBit k := by
  cases s with
  | mk q u v a b c f g h j =>
    obtain ⟨i,t,H⟩ := classify q u v a b c f g h j
    refine ⟨i.val,i.isLt,mask4 t,?_,fun k hk => H ⟨k,hk⟩⟩
    cases t <;> decide

#print axioms shape_bits

end BCert.Fourfold
