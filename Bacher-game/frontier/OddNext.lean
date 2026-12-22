import OddNeighbor

/- For every odd a the row (a,2a+1) eventually agrees with odd parity.
   Unlike the general propagation criterion, no input cutoff or finite
   window certificate is required here. -/
namespace BCert.OddRow
open Multiset
open EvenRay (triple options)
open PairWindow (pair)
variable {L : Set Pos} {a n : ℕ}

theorem neighbor_pair (law : IsPSet L) (oa : a%2=1) : pair (a+1) a ∈ L := by
  rw [Nat.add_comm a 1,PairWindow.subtract law 1 a (by decide) (by omega),PairWindow.swap]
  intro hit
  exact PairWindow.diag law 1 (by decide)
    ((PairWindow.pair_same law (by decide : 0<1) (by omega : 0<a) (by decide : 0<1) oa).mp hit)

theorem neighbor_odd (law : IsPSet L) (oa : a%2=1) (on' : n%2=1) :
    ¬triple L a (a+1) n := by
  have hit := (unit_odd law oa (by omega : 0<n)).mpr on'
  unfold triple at hit ⊢
  rw [cons_swap n 1] at hit
  rw [cons_swap n (a+1),Nat.add_comm a 1]
  have h : triple L a n 1 := hit
  exact excludeA law (by omega) (by decide) h

theorem neighbor_toggle (law : IsPSet L) (oa : a%2=1) (pn : 0<n) (en : n%2=0) :
    triple L a (a+1) (n+(a+1)) ↔ ¬triple L a (a+1) n := by
  rw [options law (by omega : 0<a) (by omega : a<a+1) (by omega),
    show a+1-a=1 by omega,unit_odd law oa (by omega), and_iff_right (by omega),
    and_iff_right (neighbor_odd law oa (by omega)),Nat.add_sub_cancel]

theorem neighbor_bridge (law : IsPSet L) (oa : a%2=1) (big : 1<a) :
    Bridge L a (a+1) a := by
  have flip : ∀ r>0, r%2=0 → (triple L a (a+1) (r+(a+1)) ↔ ¬triple L a (a+1) r) :=
    fun _ hr er => neighbor_toggle law oa hr er
  refine ⟨⟨le_rfl,fun _ _ odd => neighbor_odd law oa odd⟩,
    fun _ hr er => flip _ (by omega) er,?_⟩
  intro N
  by_contra! no
  obtain ⟨md,_,same⟩ := rigid (W:=triple L a (a+1)) (by omega : 0<a+1)
    (by omega) flip no
  have hit := (same 2 (by decide) (a+1) (by omega) (by decide) md).mpr
    (neighbor_two law (by omega) (by omega))
  apply (law _).mp hit _ _ (neighbor_pair law oa)
  exact ⟨a+1,a+1,cons_le_cons _ (singleton_le.mpr (by simp)),by omega,le_rfl,
    by rw [if_pos rfl,erase_cons_head]; rfl⟩

theorem twice_plus_one (law : IsPSet L) (oa : a%2=1) :
    ∃ N, FromOdd L a (2*a+1) N := by
  by_cases small : a=1
  · subst a
    refine ⟨0,?_⟩
    intro n hn
    unfold triple
    rw [cons_swap (2*1+1) 1]
    exact unit_odd law (by decide : (2*1+1)%2=1) hn
  have cop : a.Coprime (2*a+1) := by rw [Nat.coprime_mul_right_add_right]; simp
  have cols : Bridge L a (2*a+1-a) a := by
    rw [show 2*a+1-a=a+1 by omega]
    exact neighbor_bridge law oa (by omega)
  have seed : triple L a (2*a+1) 1 := by
    unfold triple
    rw [cons_swap 1 (2*a+1)]
    exact (unit_odd law oa (by omega : 0<2*a+1)).mpr (by omega)
  have hit := sum_move law (by omega : 0<a) (by omega : a<2*a+1) (by decide : 0<1)
    seed (cols.gone.2 _ (by omega) (by omega))
  exact advance law oa (by omega) (by omega) cop cols (by omega) (by omega) hit

#print axioms neighbor_pair
#print axioms neighbor_odd
#print axioms neighbor_toggle
#print axioms neighbor_bridge
#print axioms twice_plus_one
end BCert.OddRow
