import OddGoodRows

/- All normalized larger inputs at three starting pairs. -/
namespace BCert.OddGood.Small
open PairWindow (pair)
variable {L : Set Pos} {b k n : ℕ}

private def allowed (b n : ℕ) : Bool :=
  if b=4 then decide (n%8=0)
  else if b=10 then decide (n%20=0 ∨ n%20=18)
  else decide (n%32=0 ∨ n%32=4 ∨ n%32=12)

private def trial (b n : ℕ) : Bool :=
  (allowed b n == (T b n && P b n)) && (!T b n || decide (n%2=0))

set_option maxRecDepth 4096 in
private theorem checked (hb : EvenRow b) (hi : b<n) :
    allowed b n = (T b n && P b n) ∧ (T b n = true → n%2=0) := by
  unfold EvenRow at hb
  suffices trial b n = true by
    simp only [trial,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at this
    exact ⟨this.1,fun h => this.2.resolve_left (by simp [h])⟩
  apply cover (f:=trial b) (s:=20) (p:=160) (by decide) (by omega) _ _ hi
  · rcases hb with rfl|rfl|rfl <;> decide +kernel
  intro r hr
  unfold trial allowed
  rw [periodicT b hr,periodicP b r,show (r+160)%2=r%2 by omega,
    show (r+160)%8=r%8 by omega,show (r+160)%20=r%20 by omega,
    show (r+160)%32=r%32 by omega]

private theorem rule (hk : 0<k) (hb : EvenRow b) (hi : b<n) :
    Pass k b n ↔ allowed b n = true ∧ n%6≠2 := by
  obtain ⟨L,law⟩ := exists_game
  have range : b=1 ∨ Row b := by unfold EvenRow at hb; unfold Row;omega
  have hd : b%6=4 := by unfold EvenRow at hb;omega
  have pos : 0<n := by omega
  obtain ⟨equal,ev⟩ := checked hb hi
  rw [pass_iff law hk hd hi,pair_out law hb pos,triples law range pos,equal,Bool.and_eq_true]
  exact ⟨fun h => ⟨⟨h.2.2,h.1⟩,(even_three law pos (ev h.2.2)).mp h.2.1⟩,
    fun h => ⟨h.1.2,(even_three law pos (ev h.1.1)).mpr h.2,h.1.1⟩⟩

theorem four (hk : 0<k) (hi : 4<n) :
    Good (members [k*n,k*4,k*3]) ↔ n%24=0 ∨ n%24=16 := by
  change Pass k 4 n ↔ _
  rw [rule hk (b:=4) (Or.inl rfl) hi]
  simp [allowed]
  omega

theorem ten (hk : 0<k) (hi : 10<n) :
    Good (members [k*n,k*10,k*3]) ↔ n%60=0 ∨ n%60=18 ∨ n%60=40 ∨ n%60=58 := by
  change Pass k 10 n ↔ _
  rw [rule hk (b:=10) (Or.inr (Or.inl rfl)) hi]
  simp [allowed]
  omega

theorem sixteen (hk : 0<k) (hi : 16<n) :
    Good (members [k*n,k*16,k*3]) ↔
      n%96=0 ∨ n%96=4 ∨ n%96=12 ∨ n%96=36 ∨ n%96=64 ∨ n%96=76 := by
  change Pass k 16 n ↔ _
  rw [rule hk (b:=16) (Or.inr (Or.inr rfl)) hi]
  simp [allowed]
  omega

#print axioms four
#print axioms ten
#print axioms sixteen
end BCert.OddGood.Small
