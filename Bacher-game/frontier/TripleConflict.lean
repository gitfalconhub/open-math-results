import TripleClass

/- Two additions working separately cannot in general be used together.
   The second obstruction needs three piles. -/
namespace BCert.Single.Sixteen
set_option maxHeartbeats 0

theorem blocks : ∃ b : Book, valid b 0 = true ∧
    test b [96,64] false = true ∧ test b [192,160,12] false = true := by
  exact ⟨Build.box 160 12 0 192,by native_decide⟩

theorem incompatible : ¬Good (members [96,64]) ∧ ¬Good (members [192,160,12]) := by
  obtain ⟨b,hb,h,j⟩ := blocks
  exact ⟨fun g => Bool.noConfusion ((correct hb (by decide) h).mp g),
    fun g => Bool.noConfusion ((correct hb (by decide) j).mp g)⟩

#print axioms blocks
#print axioms incompatible
end BCert.Single.Sixteen
