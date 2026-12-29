import ClassMaster
import Mathlib.Data.Nat.ModEq

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Changing the order of the normalized coordinates preserves
the count, including nonunits and the residue zero. -/
variable {m q : ℕ}

theorem cycle (pos : 0<m) (unit : m.Coprime q) (u : ℕ) (f : ℕ → Prop) :
    number (fun j => f ((u+q*j)%m)) m = number f m := by
  let g (i : Fin m) : Fin m := ⟨(u+q*i.val)%m,Nat.mod_lt _ pos⟩
  have inj : Function.Injective g := by
    intro i j e
    have v : u+q*i.val ≡ u+q*j.val [MOD m] := congrArg Fin.val e
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime unit
      (Nat.ModEq.add_left_cancel Nat.ModEq.rfl v)).eq_of_lt_of_lt i.isLt j.isLt)
  have onto := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩).2
  unfold number
  apply sum_bij (fun j _ => (u+q*j)%m)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)
  · intro i hi j hj v
    exact (Nat.ModEq.cancel_left_of_coprime unit
      (Nat.ModEq.add_left_cancel Nat.ModEq.rfl
        (show u+q*i ≡ u+q*j [MOD m] from v))).eq_of_lt_of_lt
          (mem_range.mp hi) (mem_range.mp hj)
  · intro z hz
    obtain ⟨j,b⟩ := onto ⟨z,mem_range.mp hz⟩
    exact ⟨j.val,mem_range.mpr j.isLt,congrArg Fin.val b⟩
  intro j _
  rfl

#print axioms cycle
end
end BCert.Cylinder
