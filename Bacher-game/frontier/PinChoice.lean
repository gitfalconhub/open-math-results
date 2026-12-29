import PinPacket

/-! Remove the negative family hypothesis. Every arithmetic packet
gives a specific good four-set or a paid final 1010. The inner set
uses the shared heap 4(K−1), at the actual triangular column. -/
namespace BCert.Row12.Falling
open Progression UnitRows Early BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {n k r u : ℕ}

def partner (k r : ℕ) := if r%2=0 then r+k else r
def partnerHeap (k r : ℕ) := 4*(spot 1 k (partner k r))

theorem partner_test (law : IsPSet L) (ko : k%2=1) (m : Marked L k r) :
    Accept k (partnerHeap k r) ↔ ¬(Probe L 1 k r ↔ r%2=0) := by
  obtain ⟨p,g,_,q⟩ := m
  have pos : 0<partner k r := by unfold partner; split <;> omega
  have z := UnitRows.test law (by decide : 0<1) (show 0<k by omega) pos
  rw [Nat.one_mul,Nat.one_mul] at z
  unfold partnerHeap
  rw [z]
  by_cases e : r%2=0
  · have no : PairWindow.pair k r ∉ L := fun h => by have := q.mp h; omega
    obtain ⟨a,b⟩ := toggle law (show 0<k by omega) p
    simp only [partner,if_pos e,a,b]
    tauto
  have bit := q.mpr (by omega)
  simp [partner,e,bit]

theorem extra_distinct {s : ℕ} (l : r<k) (h : s<k)
    (eq : partnerHeap k r = partnerHeap k s) : r=s := by
  unfold partnerHeap spot partner at eq
  split_ifs at eq <;> omega

theorem Packet.inner_test (law : IsPSet L) (h : Packet u n) :
    Accept (2*n) (4*(2*u)) ↔
      ¬LeftCertificate.Pin.mixed L (2*(2*u+1+1)) (2*n-2) 4 4 := by
  have hn := h.size
  have order := h.middle.2.1
  have mark := h.middle.read law h.upper
  have po : PairWindow.pair n u ∈ L := by
    rw [PairWindow.swap]
    exact mark.2.2.2.mpr h.odd
  have pp : PairWindow.pair (2*n) (2*u) ∈ L :=
    (BacherScaling.scale_iff (by decide : 0<2) law (PairWindow.pair n u)).mpr po
  have ready : T (4*n) ≤ 4*u := by
    have small := h.small
    have sm := Nat.mul_le_mul (show 4*n ≤ 2*(2*n-2)+20 by omega)
      (show 4*n+2 ≤ 2*(2*n-2)+20 by omega)
    rw [sq] at small
    rw [Nat.mul_add,Nat.mul_two] at sm
    unfold T
    rw [if_neg (by omega),sq]
    omega
  have phase := tail law (by omega : 0<4*n) ready
  rw [Phase,if_neg (by omega),if_neg (by omega),Nat.mul_div_mul_left u n (by decide : 0<4)] at phase
  unfold Accept LeftCertificate.Pin.mixed
  rw [Row12.joint_iff law (by omega : 0<2*n) (by omega : 2*n<2*u),
    show 2*(2*n-2)-4+4+4=4*n by omega,show 2*(2*u+1+1)-4=4*u by omega,
    show 2*(2*n)=4*n by omega,show 2*(2*u)=4*u by omega,phase.2.1]
  simp [pp,h.gate]

def four (k n : ℕ) :=
  ∃ r, 2*n-2 ≤ r ∧ r ≤ 2*n+1 ∧ Accept k (partnerHeap k r)

theorem Packet.stripe (law : IsPSet L) (h : Packet u n) (f : ¬four (2*u+1) n) :
    repeated (Travel.sample L (2*u+1) (horizon (2*u+1))) (2*n-2) 2 := by
  have hn := h.size
  have hu := h.middle.2.1
  have term (j : ℕ) (lo : j < 4) :
      Travel.sample L (2*u+1) (horizon (2*u+1)) (2*n-2+j) ↔ (2*n-2+j)%2=0 := by
    rw [quick law (by omega) (by omega)]
    by_contra no
    exact f ⟨2*n-2+j,by omega,by omega,(partner_test law (by omega : (2*u+1)%2=1)
      ((h.outside j lo).read law (by omega))).mpr no⟩
  intro j hi
  refine ⟨(term (2*j) (by omega)).mpr (by omega),?_⟩
  rw [Nat.add_assoc]
  intro on
  have := (term (2*j+1) (by omega)).mp on
  omega

theorem Packet.alternative (law : IsPSet L) (h : Packet u n) :
    four (2*u+1) n ∨ Accept (2*n) (4*(2*u)) ∨
      (repeated (Travel.sample L (2*u+1) (horizon (2*u+1))) (2*n-2) 2 ∧
        ∃ b, placed L (2*u+1) (2*n-2) b ∧ live L (2*u+1) b) := by
  by_cases f : four (2*u+1) n
  · exact .inl f
  by_cases g : Accept (2*n) (4*(2*u))
  · exact .inr (.inl g)
  have last := h.stripe law f
  have pin := Classical.byContradiction (fun no => g ((h.inner_test law).mpr no))
  obtain ⟨b,p⟩ := mixed_band law (by have := h.size; omega) h.small pin last
  exact .inr (.inr ⟨last,b,p,p.real⟩)

#print axioms partner_test
#print axioms extra_distinct
#print axioms Packet.inner_test
#print axioms Packet.stripe
#print axioms Packet.alternative
end BCert.Row12.Falling
