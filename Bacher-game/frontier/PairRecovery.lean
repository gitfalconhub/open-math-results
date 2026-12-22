import LocalBuild
import SeventyScale
import SingleFrontier

/- A witness in the repeating part of each relevant row yields
   infinitely many individual additions. Scaling then covers nonprimitive
   pairs. No claim about simultaneous additions is used here. -/
namespace BCert.LocalWindow
open _root_.BCert.Single

def works (old b : Book) (s : List ℕ) (n p : ℕ) : Bool :=
  decide (s.Nodup ∧ 0 < n ∧ 0 < p) && (s.all fun x => decide (x < n)) &&
  test old s true && s.sublists.all fun c =>
    ready b n p (c,0) && readAt b c n == some true

/-- Every fixed anchor must satisfy this condition on all late members. -/
def Admissible (s : List ℕ) (x : ℕ) : Prop :=
  ∀ i ∈ s, i ∣ 2*x → 2*i ∣ x

def Recurrent (s : List ℕ) : Prop :=
  ∀ M : ℕ, ∃ x > M, Extends s x ∧ Admissible s x

def exceptional (s : List ℕ) : Prop :=
  s=[65,4] ∨ s=[73,4] ∨ s=[81,4]

instance (s : List ℕ) : Decidable (exceptional s) := by unfold exceptional; infer_instance

def support (s : List ℕ) (d n p : ℕ) : Bool :=
  decide (exceptional s) ||
    s.all fun t => decide (2*t ∣ d*p ∧ (t ∣ 2*(d*n) → 2*t ∣ d*n))

def covers (old b : Book) (s : List ℕ) (z : Build.Hint) : Bool :=
  let d := (s.headD 0) / z.big
  decide (0 < d ∧ s=(Build.entry z).map (d * ·)) &&
  works old b (Build.entry z) z.witness (z.period * (2*z.big) * (2*z.small)) &&
  support s d z.witness (z.period * (2*z.big) * (2*z.small))

def pairs (h : ℕ) : List (List ℕ) :=
  (List.range' 1 h).flatMap fun k => (List.range' 1 (k-1)).map (fun m => [k,m])

def allPairs (old b : Book) (h : ℕ) (plan : List Build.Hint) : Bool :=
  (pairs h).all fun s => test old s false || plan.any (covers old b s)

variable {old b : Book} {s : List ℕ} {n p m k h B : ℕ} {plan : List Build.Hint}

theorem progression (hb : valid old B=true) (ok : check old b h=true)
    (trial : works old b s n p=true) :
    ∀ M : ℕ, M < n+p*(M+1) ∧ Extends s (n+p*(M+1)) := by
  simp only [works,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at trial
  obtain ⟨⟨⟨⟨nd,pos,step⟩,bound⟩,seed⟩,pass⟩ := trial
  obtain ⟨L,law⟩ := exists_game
  intro M
  let u := n+p*(M+1)
  have lo : M+1 ≤ p*(M+1) := by simpa using Nat.mul_le_mul_right (M+1) step
  have fresh : u ∉ s := fun t => by have := bound _ t; unfold u at this;omega
  change M < u ∧ Extends s u
  refine ⟨by unfold u;omega,by unfold u;omega,fresh,?_⟩
  rw [extension_tests law _ nd fresh]
  refine ⟨(Single.correct hb nd seed).mpr rfl,?_⟩
  intro c hc
  obtain ⟨r,e⟩ := pass c hc
  have hit : readAt b c u=some true := by
    change sample b (n+p*(M+1)) (c,0)=some true
    have each (j : ℕ) : sample b (n+p*j) (c,0)=some true := by
      induction j with
      | zero => simpa [sample] using e
      | succ j ih =>
        rw [Nat.mul_succ,←Nat.add_assoc,shiftSample r (by omega)]
        exact ih
    exact each _
  exact (correct law hb ok _ _ _ _ rfl hit).mpr rfl

theorem scaled {d v : ℕ} (pd : 0 < d) (nd : s.Nodup) (h : Extends s v) :
    Extends (s.map (d * ·)) (d*v) := by
  obtain ⟨pos,out,g⟩ := h
  refine ⟨Nat.mul_pos pd pos,?_,?_⟩
  · intro t
    obtain ⟨u,m,e⟩ := List.mem_map.mp t
    exact out (Nat.mul_left_cancel pd e ▸ m)
  exact (scaled_members pd (List.nodup_cons.mpr ⟨out,nd⟩)).mpr g

theorem stable {d : ℕ} (ok : support s d n p=true) (ex : ¬exceptional s)
    (j : ℕ) : Admissible s (d*(n+p*j)) := by
  simp only [support,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  intro t ht
  obtain ⟨dp,step⟩ := ok.resolve_left ex t ht
  have dv : 2*t ∣ d*p*j := dvd_mul_of_dvd_left dp j
  have dt : t ∣ 2*(d*p*j) :=
    dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left t 2) dv) _
  rw [Nat.mul_add,←Nat.mul_assoc d p j,Nat.mul_add]
  intro h
  have l := Nat.dvd_sub h dt
  rw [Nat.add_sub_cancel] at l
  exact dvd_add (step l) dv

theorem from_witness {z : Build.Hint} (hb : valid old B=true) (ok : check old b h=true)
    (cert : covers old b s z=true) :
    Unbounded s ∧ (¬exceptional s → Recurrent s) := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨pd,E⟩,worksOK⟩,arithmetic⟩ := cert
  have line := progression hb ok worksOK
  simp only [works,Bool.and_eq_true,decide_eq_true_eq] at worksOK
  have nd := worksOK.1.1.1.1
  have both (M : ℕ) : ∃ x > M, Extends s x ∧ (¬exceptional s → Admissible s x) := by
    obtain ⟨lt,v⟩ := line M
    have next := scaled pd nd v
    rw [← E] at next
    refine ⟨_,lt_of_lt_of_le lt ?_,next,fun ex => stable arithmetic ex _⟩
    simpa using Nat.mul_le_mul_right
      (z.witness + z.period * (2*z.big) * (2*z.small) * (M+1)) pd
  constructor
  · intro M
    obtain ⟨x,lt,ext,_⟩ := both M
    exact ⟨x,lt,ext⟩
  intro ex M
  obtain ⟨x,lt,ext,g⟩ := both M
  exact ⟨x,lt,ext,g ex⟩

theorem every_pair (hb : valid old B=true) (ok : check old b h=true)
    (all : allPairs old b h plan=true) (pm : 0 < m) (lt : m < k) (le : k ≤ h)
    (good : Good (members [k,m])) :
    Unbounded [k,m] ∧ (¬exceptional [k,m] → Recurrent [k,m]) := by
  have pair : [k,m] ∈ pairs h := by
    exact List.mem_flatMap.mpr ⟨k,memRange (by omega) (by omega),
      List.mem_map.mpr ⟨m,memRange pm (by omega),rfl⟩⟩
  have t := List.all_eq_true.mp all _ pair
  rw [Bool.or_eq_true] at t
  rcases t with fail|pass
  · exact Bool.noConfusion ((Single.correct hb (by simp;omega) fail).mp good)
  obtain ⟨z,_,hit⟩ := List.any_eq_true.mp pass
  exact from_witness hb ok hit

#print axioms progression
#print axioms scaled
#print axioms stable
#print axioms from_witness
#print axioms every_pair
end BCert.LocalWindow
