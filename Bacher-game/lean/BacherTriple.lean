import BacherDefs

open Multiset OMA.S_mo_401753

namespace BacherTriple

set_option linter.unusedSimpArgs false

abbrev M := Multiset ℕ
abbrev du (a b : ℕ) : M := a ::ₘ b ::ₘ 0
abbrev tri (a b c : ℕ) : M := a ::ₘ b ::ₘ c ::ₘ 0

private theorem pick_cons (u v x : ℕ) (s : M) :
    du u v ≤ x ::ₘ s ↔
      (u = x ∧ v ∈ s) ∨ (v = x ∧ u ∈ s) ∨ du u v ≤ s := by
  constructor
  · intro h
    by_cases hu : u = x
    · subst x
      left
      exact ⟨rfl, by simpa [du] using h⟩
    by_cases hv : v = x
    · subst x
      right; left
      exact ⟨rfl, by change u ::ₘ v ::ₘ 0 ≤ v ::ₘ s at h; rw [cons_swap u v] at h; simpa using h⟩
    right; right
    exact (le_cons_of_notMem (by simp [du, Ne.symm hu, Ne.symm hv])).mp h
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | h)
    · simpa [du] using h
    · change u ::ₘ v ::ₘ 0 ≤ v ::ₘ s
      rw [cons_swap u v]; simpa using h
    · exact h.trans (le_cons_self _ _)

private def step (u v : ℕ) (s : M) : M :=
  if u = v then v ::ₘ s else (max u v - min u v) ::ₘ min u v ::ₘ s

private theorem step_swap (u v : ℕ) (s : M) : step u v s = step v u s := by
  by_cases e : u = v
  · subst v; rfl
  · simp [step,e,Ne.symm e,max_comm,min_comm]

private theorem ordered (u v : ℕ) (s : M) (hv : 0 < v) (h : v ≤ u) :
    Move (u ::ₘ v ::ₘ s) (step u v s) := by
  refine ⟨u,v,?_,hv,h,?_⟩
  · exact cons_le_cons _ (cons_le_cons _ (zero_le _))
  · simp [step, max_eq_left h, min_eq_right h]

private theorem legal (u v : ℕ) (s : M) (hu : 0 < u) (hv : 0 < v) :
    Move (u ::ₘ v ::ₘ s) (step u v s) := by
  rcases le_total u v with h | h
  · rw [cons_swap u v,step_swap]
    exact ordered _ _ _ hu h
  · exact ordered _ _ _ hv h

private theorem forced (u v : ℕ) (p q s : M) (h : v ≤ u) (ep : p = u ::ₘ v ::ₘ s)
    (eqn : q = if u = v then p.erase u else (u-v) ::ₘ p.erase u) :
    q = step u v s := by simp [eqn,ep,step,max_eq_left h,min_eq_right h]

private theorem pairs (a b : ℕ) (ha : 0<a) (hb : 0<b) (q : M) :
    Move (du a b) q ↔ q=step a b 0 := by
  constructor
  · rintro ⟨u,v,h,_,hle,eqn⟩
    rw [show du a b = a ::ₘ ({b} : M) from rfl, pick_cons] at h
    rcases h with ⟨rfl, hh⟩ | ⟨rfl,hh⟩ | hh
    · simp only [mem_singleton] at hh
      subst v
      exact forced _ _ _ _ _ hle rfl eqn
    · simp only [mem_singleton] at hh
      subst u
      rw [step_swap]
      exact forced _ _ _ _ _ hle (cons_swap _ _ _) eqn
    · have hcard := card_le_card hh
      simp [du] at hcard
  · rintro rfl
    exact legal a b 0 ha hb

private theorem triples (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (q : M) :
    Move (tri a b c) q ↔
      q=step a b {c} ∨ q=step a c {b} ∨ q=step b c {a} := by
  constructor
  · rintro ⟨u,v,h,_,hle,eqn⟩
    rw [show tri a b c = a ::ₘ du b c from rfl, pick_cons] at h
    rcases h with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | hh
    · simp [du] at hh
      rcases hh with rfl|rfl
      · exact Or.inl (forced _ _ _ _ _ hle rfl eqn)
      · exact Or.inr (Or.inl (forced _ _ _ _ _ hle (by simp [tri,← singleton_add,add_assoc,add_comm,add_left_comm]) eqn))
    · simp [du] at hh
      rcases hh with rfl|rfl
      · left; rw [step_swap]
        exact forced _ _ _ _ _ hle (by simp [tri,← singleton_add,add_assoc,add_comm,add_left_comm]) eqn
      · right; left; rw [step_swap]
        exact forced _ _ _ _ _ hle (by simp [tri,← singleton_add,add_assoc,add_comm,add_left_comm]) eqn
    · rw [show du b c = b ::ₘ ({c} : M) from rfl,pick_cons] at hh
      rcases hh with ⟨rfl,hh⟩ | ⟨rfl,hh⟩ | hh
      · simp only [mem_singleton] at hh; subst v
        right; right
        exact forced _ _ _ _ _ hle (by simp [tri,← singleton_add,add_assoc,add_comm,add_left_comm]) eqn
      · simp only [mem_singleton] at hh; subst u
        right; right; rw [step_swap]
        exact forced _ _ _ _ _ hle (by simp [tri,← singleton_add,add_assoc,add_comm,add_left_comm]) eqn
      · have hcard := card_le_card hh
        simp [du] at hcard
  · rintro (rfl|rfl|rfl)
    · exact legal a b {c} ha hb
    · simpa [tri,← singleton_add,add_assoc,add_comm,add_left_comm] using legal a c {b} ha hc
    · simpa [tri,← singleton_add,add_assoc,add_comm,add_left_comm] using legal b c {a} hb hc

private def slot (a : ℕ) (s : M) : M := if a = 0 then s else a ::ₘ s
private def rest (a b : ℕ) : M := slot a (slot b 0)
private def liftP (a b : ℕ) : M := 1 ::ₘ rest a b

private theorem slot_cons (a x : ℕ) (s : M) :
    slot a (x ::ₘ s) = x ::ₘ slot a s := by
  by_cases e : a = 0 <;> simp [slot,e,cons_swap]

private theorem rest_comm (a b : ℕ) : rest a b = rest b a := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [rest,slot,ha,hb,← singleton_add,add_comm]

private theorem oneStep (a : ℕ) (ha : 0<a) (s : M) :
    step 1 a s = 1 ::ₘ slot (a-1) s := by
  rcases eq_or_lt_of_le (show 1 ≤ a by omega) with e|e
  · subst a; simp [step,slot]
  · simp [step,slot,ne_of_lt e,max_eq_right e.le,min_eq_left e.le,show a-1 ≠ 0 by omega,cons_swap]

private theorem innerStep (a b : ℕ) (ha : 0<a) (hb : 0<b) (s : M) :
    step a b s = slot (min a b) (slot (max a b-min a b) s) := by
  rcases lt_trichotomy a b with e|e|e
  · simp [step,slot,ne_of_lt e,max_eq_right e.le,min_eq_left e.le,show b-a ≠ 0 by omega,
      Nat.ne_of_gt ha,cons_swap]
  · subst b; simp [step,slot,Nat.ne_of_gt ha]
  · simp [step,slot,ne_of_gt e,max_eq_left e.le,min_eq_right e.le,show a-b ≠ 0 by omega,
      Nat.ne_of_gt hb,cons_swap]

private theorem lift_rule {L : Set M} (law : IsPSet L) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    liftP a b ∈ L ↔ liftP (a-1) b ∉ L ∧ liftP a (b-1) ∉ L ∧
      liftP (min a b) (max a b-min a b) ∉ L := by
  have e : liftP a b = tri 1 a b := by simp [liftP,rest,slot,ha.ne',hb.ne',tri]
  have ea : step 1 a {b} = liftP (a-1) b := by
    rw [oneStep a ha]; simp [liftP,rest,slot,hb.ne']
  have eb : step 1 b {a} = liftP a (b-1) := by
    rw [oneStep b hb]
    change 1 ::ₘ slot (b-1) {a} = 1 ::ₘ slot a (slot (b-1) 0)
    rw [show ({a} : M) = a ::ₘ 0 from rfl,slot_cons]; simp [slot,ha.ne']
  have ec : step a b {1} = liftP (min a b) (max a b-min a b) := by
    rw [innerStep a b ha hb]
    change slot _ (slot _ (1 ::ₘ 0)) = 1 ::ₘ slot _ (slot _ 0)
    rw [slot_cons,slot_cons]
  rw [law,e]
  simp only [triples 1 a b (by omega) ha hb,ea,eb,ec]
  aesop

private theorem rest_rule {L : Set M} (law : IsPSet L) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    rest a b ∈ L ↔ rest (min a b) (max a b-min a b) ∉ L := by
  have e : rest a b = du a b := by simp [rest,slot,ha.ne',hb.ne',du]
  rw [law,e]
  simp [pairs a b ha hb,innerStep a b ha hb,rest]

private theorem singleton_loses {L : Set M} (law : IsPSet L) (x : ℕ) : ({x} : M) ∈ L := by
  apply (law _).2
  rintro q ⟨a,b,h,_,_,_⟩
  have hc := card_le_card h
  simp at hc

private theorem unit_pair {L : Set M} (law : IsPSet L) (b : ℕ) :
    1 ::ₘ slot b 0 ∈ L ↔ b%2=0 := by
  induction b with
  | zero => simpa [slot] using singleton_loses law 1
  | succ b ih =>
    have e : 1 ::ₘ slot (b+1) 0 = du 1 (b+1) := by simp [slot,du]
    rw [law,e]
    have he : step 1 (b+1) 0 = 1 ::ₘ slot b 0 := by rw [oneStep (b+1) (Nat.zero_lt_succ b)]; simp
    simp only [pairs 1 (b+1) (by omega) (by omega),he,forall_eq,ih]
    omega

private theorem no_companion {L : Set M} (law : IsPSet L) (b : ℕ) : rest 0 b ∈ L := by
  by_cases hb : b=0
  · subst b
    change (0 : M) ∈ L
    apply (law _).2
    rintro q ⟨u,v,h,_,_,_⟩
    have hc := card_le_card h
    simp at hc
  · simpa [rest,slot,hb] using singleton_loses law b

private theorem classification {L : Set M} (law : IsPSet L) (a b : ℕ) :
    liftP a b ∈ L ↔
    (a%2=1 ∧ b%2=1) ∨ (a%2=0 ∧ b%2=0 ∧ rest a b ∈ L) := by
  induction e : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases ha : a=0
    · subst a
      have hL : liftP 0 b ∈ L ↔ b%2=0 := by simpa [liftP,rest,slot] using unit_pair law b
      simp [hL,no_companion law b]
    by_cases hb : b=0
    · subst b
      have hL : liftP a 0 ∈ L ↔ a%2=0 := by simpa [liftP,rest,slot] using unit_pair law a
      have hR : rest a 0 ∈ L := by rw [rest_comm]; exact no_companion law a
      simp [hL,hR]
    have pa : 0<a := by omega
    have pb : 0<b := by omega
    have e1 := ih ((a-1)+b) (by omega) (a-1) b rfl
    have e2 := ih (a+(b-1)) (by omega) a (b-1) rfl
    have e3 := ih (min a b+(max a b-min a b)) (by omega) (min a b) (max a b-min a b) rfl
    rw [lift_rule law pa pb,e1,e2,e3,rest_rule law pa pb]
    clear ih e e1 e2 e3 n
    have A : (a-1)%2 = 1-a%2 := by omega
    have B : (b-1)%2 = 1-b%2 := by omega
    have Ar : a%2=0 ∨ a%2=1 := by omega
    have Br : b%2=0 ∨ b%2=1 := by omega
    rcases le_total a b with hab|hba
    · have D : (b-a)%2=(a%2+b%2)%2 := by omega
      rcases Ar with ar|ar <;> rcases Br with br|br <;>
        simp [min_eq_left hab,max_eq_right hab,A,B,D,ar,br]
    · have D : (a-b)%2=(a%2+b%2)%2 := by omega
      rcases Ar with ar|ar <;> rcases Br with br|br <;>
        simp [min_eq_right hba,max_eq_left hba,A,B,D,ar,br]

/-- Exact classification of every three-pile position containing a unit. -/
theorem triple_outcome {L : Set M} (law : IsPSet L) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    tri 1 a b ∈ L ↔
    (a%2=1 ∧ b%2=1) ∨ (a%2=0 ∧ b%2=0 ∧ du a b ∈ L) := by
  simpa [liftP,rest,slot,ha.ne',hb.ne',tri,du] using classification law a b

#print axioms triple_outcome

private theorem move_shape (p q : M) :
    Move p q ↔ ∃ a b s, 0<b ∧ b≤a ∧ p=a ::ₘ b ::ₘ s ∧ q=step a b s := by
  constructor
  · rintro ⟨a,b,pick,hb,hba,hq⟩
    obtain ⟨s,hs⟩ := Multiset.le_iff_exists_add.mp pick
    have hp : p=a ::ₘ b ::ₘ s := by simpa using hs
    exact ⟨a,b,s,hb,hba,hp,forced a b p q s hba hp hq⟩
  · rintro ⟨a,b,s,hb,hba,rfl,rfl⟩
    exact ordered a b s hb hba

private def scale (d : ℕ) (p : M) := p.map (d*·)

private theorem scale_step {d a b : ℕ} (hd : 0<d) (hba : b≤a) (s : M) :
    scale d (step a b s) = step (d*a) (d*b) (scale d s) := by
  have h : d*b ≤ d*a := Nat.mul_le_mul_left d hba
  by_cases e : a=b
  · subst a; simp [scale,step]
  · have e' : d*a ≠ d*b := by exact fun hh => e (Nat.eq_of_mul_eq_mul_left hd hh)
    simp [scale,step,e,e',max_eq_left hba,min_eq_right hba,max_eq_left h,min_eq_right h,Nat.mul_sub]

private theorem move_scaled {d : ℕ} (hd : 0<d) (p q : M) :
    Move (scale d p) q ↔ ∃ r, Move p r ∧ q=scale d r := by
  constructor
  · rw [move_shape]
    rintro ⟨a,b,s,hb,hba,hp,hq⟩
    obtain ⟨u,hu,eu,ep⟩ := (map_eq_cons (d*·) p _ _).mpr hp
    obtain ⟨v,hv,ev,er⟩ := (map_eq_cons (d*·) (p.erase u) _ _).mpr ep
    subst a; subst b
    let r := (p.erase u).erase v
    have pe : p = u ::ₘ v ::ₘ r := by
      dsimp [r]; rw [cons_erase hv,cons_erase hu]
    have pba : v≤u := Nat.le_of_mul_le_mul_left hba hd
    have vb : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
    refine ⟨step u v r,(move_shape _ _).2 ⟨u,v,r,vb,pba,pe,rfl⟩,?_⟩
    rw [scale_step hd pba,hq]
    exact congrArg (step (d*u) (d*v)) er.symm
  · rintro ⟨r,hm,rfl⟩
    obtain ⟨a,b,s,hb,hba,rfl,rfl⟩ := (move_shape _ _).1 hm
    exact (move_shape _ _).2 ⟨d*a,d*b,scale d s,Nat.mul_pos hd hb,Nat.mul_le_mul_left d hba,
      by simp [scale],scale_step hd hba s⟩

private theorem pulled {L : Set M} (law : IsPSet L) {d : ℕ} (hd : 0<d) :
    IsPSet {p | scale d p ∈ L} := by
  intro p
  change scale d p ∈ L ↔ ∀ r, Move p r → scale d r ∉ L
  rw [law]
  constructor
  · intro H r hr
    exact H _ ((move_scaled hd _ _).2 ⟨r,hr,rfl⟩)
  · intro H q hq
    obtain ⟨r,hr,rfl⟩ := (move_scaled hd _ _).1 hq
    exact H r hr

theorem scaled_triple_outcome {L : Set M} (law : IsPSet L) {d a b : ℕ}
    (hd : 0<d) (ha : 0<a) (hb : 0<b) :
    tri d (d*a) (d*b) ∈ L ↔
    (a%2=1 ∧ b%2=1) ∨ (a%2=0 ∧ b%2=0 ∧ du (d*a) (d*b) ∈ L) := by
  simpa [scale,tri,du] using triple_outcome (pulled law hd) ha hb

theorem even_ratio_pair {L : Set M} (law : IsPSet L) {d a : ℕ}
    (hd : 0<d) (ha : 0<a) (he : a%2=0) : du d (d*a) ∈ L := by
  have hp := (unit_pair (pulled law hd) a).2 he
  simpa [slot,ha.ne',scale,du] using hp

theorem even_quotient_chain_triple {L : Set M} (law : IsPSet L) {d u v : ℕ}
    (hd : 0<d) (hu : 0<u) (hv : 0<v) (eu : u%2=0) (ev : v%2=0) :
    tri d (d*u) (d*u*v) ∈ L := by
  rw [Nat.mul_assoc,scaled_triple_outcome law hd hu (Nat.mul_pos hu hv)]
  right
  refine ⟨eu,by simp [Nat.mul_mod,eu],?_⟩
  simpa [Nat.mul_assoc] using even_ratio_pair law (Nat.mul_pos hd hu) hv ev

#print axioms scaled_triple_outcome
#print axioms even_quotient_chain_triple

end BacherTriple
