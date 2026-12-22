import RaySymmetry
import SingleBook

namespace BCert.RayProjection
open Single
open Multiset
variable {L : Set Pos} {a b u p x : ℕ}

def Period (a b p : ℕ) := ∃ M : ℕ, ∀ x ≥ M, Extends [b,a] (x+p) ↔ Extends [b,a] x

def Both (a b : ℕ) :=
  ∀ M : ℕ, ∃ x > M, Extends [b,a] x ∧ Safe a x ∧ Safe b x

theorem transfer (law : IsPSet L) (h : Ray a b) (g : Good (members [b,a]))
    (big : b < x) : Extends [b,a] x ↔ Hit L a b x := by
  have lt := h.lt
  have pos : 0<x := by omega
  have fresh : x ∉ [b,a] := by simp;omega
  have single : x ::ₘ 0 ∈ L := by
    rw [law]
    rintro _ ⟨_,_,sel,_⟩
    have small := card_le_card sel
    simp at small
  rw [Extends,and_iff_right pos,and_iff_right fresh,
    extension_tests law [b,a] (by simp;omega) fresh,and_iff_right g,
    show [b,a].sublists = [[],[b],[a],[b,a]] from rfl]
  simp only [List.forall_mem_cons]
  exact ⟨fun m => ⟨⟨m.2.2.1,m.2.2.2.1⟩,m.2.1⟩,
    fun t => ⟨single,t.2,t.1.1,t.1.2,by simp⟩⟩

theorem infinite_choices (law : IsPSet L) (h : Ray a b) (g : Good (members [b,a])) :
    Unbounded [b,a] ↔ Active L a b := by
  have hi := h.large
  constructor
  · intro many
    obtain ⟨x,big,pass⟩ := many (start a b)
    obtain ⟨u,w,e⟩ := h.reduce x
    exact ⟨u,w,(same law h w.1 big.le e).mpr ((transfer law h g (by omega)).mp pass).1⟩
  rintro ⟨u,w,c⟩ M
  obtain ⟨x,gt,high,e,p,_⟩ := realize law h u M
  exact ⟨x,gt,(transfer law h g (by omega)).mpr ⟨(same law h high w.1 e).mpr c,p⟩⟩

theorem safe_choices (law : IsPSet L) (h : Ray a b) (g : Good (members [b,a])) :
    Both a b ↔ ∃ u, Window a b u ∧ Column L a b u ∧ Safe a u := by
  rw [←project law h (F:=Safe a) (fun e => safe_same e)]
  constructor
  · intro many M
    obtain ⟨x,big,pass,l,r⟩ := many (M+b)
    exact ⟨x,by omega,(transfer law h g (by omega)).mp pass,l,r⟩
  intro many M
  obtain ⟨x,big,pass,l,r⟩ := many (M+b)
  exact ⟨x,by omega,(transfer law h g (by omega)).mpr pass,l,r⟩

theorem period_hit (law : IsPSet L) (h : Ray a b) (g : Good (members [b,a])) :
    Period a b p ↔ Cycle L a b p := by
  constructor
  · rintro ⟨M,m⟩
    refine ⟨M+b+1,?_⟩
    intro x hx
    rw [←transfer law h g (by omega : b<x+p),←transfer law h g (by omega : b<x)]
    exact m _ (by omega)
  rintro ⟨M,m⟩
  refine ⟨M+b+1,?_⟩
  intro x hx
  rw [transfer law h g (by omega : b<x+p),transfer law h g (by omega : b<x)]
  exact m _ (by omega)

theorem period_test (law : IsPSet L) (h : Ray a b) (g : Good (members [b,a]))
    (many : Unbounded [b,a]) : Period a b p ↔ 2*b ∣ p ∧ Symmetry L a b p :=
  (period_hit law h g).trans (criterion law h ((infinite_choices law h g).mp many))

theorem power_period (h : Ray a b) (g : Good (members [b,a])) (many : Unbounded [b,a])
    {j : ℕ} (pow : a=2^j) : Period a b p ↔ 2*a*b ∣ p := by
  obtain ⟨L,law⟩ := exists_game
  exact (period_hit law h g).trans (sharp law h ((infinite_choices law h g).mp many) pow)

#print axioms transfer
#print axioms infinite_choices
#print axioms safe_choices
#print axioms period_hit
#print axioms period_test
#print axioms power_period
end BCert.RayProjection
