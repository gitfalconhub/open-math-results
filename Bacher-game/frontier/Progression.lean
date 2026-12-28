import JointTwelve
import Row12Joint

/-!
Two simultaneous additions to 1 and 2 in Roland Bacher's subtraction game.
The game convention follows Sudharsan Rajendiran. This file builds on BCert's
four-heap row, scaling, common-phase and two-addition results. See progression.md
for the precise scope and credits.
-/

namespace BCert.Row12.Progression
open BCert.Residues

/-- A repeated choice cutting down a set of future vertices gives a clique. -/
private theorem nested {S : Type} (s₀ : S) (C : S → Set ℕ)
    (step : ∀ s : S, ∃ p : ℕ × S, p.1 ∈ C s ∧ 0 < p.1 ∧
      C p.2 ⊆ C s ∧ ∀ y ∈ C p.2, p.1 < y ∧
        Good (members [4*y,4*p.1,2,1])) :
    ∃ ξ, Compatible ξ := by
  classical
  let pick (s : S) := Classical.choose (step s)
  have rule (s : S) : (pick s).1 ∈ C s ∧ 0 < (pick s).1 ∧
      C (pick s).2 ⊆ C s ∧ ∀ y ∈ C (pick s).2, (pick s).1 < y ∧
        Good (members [4*y,4*(pick s).1,2,1]) :=
    Classical.choose_spec (step s)
  let st : ℕ → S := Nat.rec (motive := fun _ => S) s₀ (fun _ s => (pick s).2)
  let f (i : ℕ) := (pick (st i)).1
  have aux (i : ℕ) : f i ∈ C (st i) ∧ 0 < f i ∧
      C (st (i+1)) ⊆ C (st i) ∧ ∀ y ∈ C (st (i+1)), f i < y ∧
        Good (members [4*y,4*f i,2,1]) := rule (st i)
  have sub (i j : ℕ) (h : i ≤ j) : C (st j) ⊆ C (st i) := by
    induction j, h using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact Set.Subset.trans (aux j).2.2.1 ih
  have all (i j : ℕ) (h : i < j) : f i < f j ∧ Good (members [4*f j,4*f i,2,1]) :=
    (aux i).2.2.2 _ (sub (i+1) j h (aux j).1)
  let g (i : ℕ) := 4*f i
  have inc : StrictMono g := by
    intro i j h
    exact Nat.mul_lt_mul_of_pos_left (all i j h).1 (by decide : 0 < 4)
  have pos : ∀ a ∈ initial, 0 < a := by
    intro a ha
    simp [initial] at ha
    omega
  have joint (i j : ℕ) (h : i < j) : Joint initial (g i) (g j) := by
    rw [show g i = 4*f i from rfl, baseJoint]
    exact (all i j h).2
  have clique : ∃ T : Set ℕ, T.Infinite ∧ (∀ x ∈ T, 0<x ∧ x ∉ initial) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Joint initial x y := by
    refine ⟨Set.range g, Set.infinite_range_of_injective inc.injective, ?_, ?_⟩
    · rintro _ ⟨i,rfl⟩
      have hp := (aux i).2.1
      simp [initial,g]
      omega
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg g e)) with h | h
    · exact joint i j h
    exact (joint j i h).swap
  obtain ⟨ξ,h⟩ := (BCert.Residues.joint_iff initial pos).mp clique
  exact ⟨ξ,(common_limit ξ).mpr h⟩

/-- The first pass can use arbitrary parity for remaining multipliers.
    The second keeps them odd. -/
private def width (b : Bool) : ℕ := if b then 2 else 1

private def carrier (b : Bool) (A N : ℕ) : Set ℕ :=
  {y | ∃ t : ℕ, 0 < t ∧ t ≡ 1 [MOD width b * N] ∧ y = A*t}

private theorem refines {b : Bool} {A N B M : ℕ}
    (h : B ∈ carrier b A N) (d : N ∣ M) :
    carrier b B M ⊆ carrier b A N := by
  obtain ⟨c,hc,ec,rfl⟩ := h
  rintro _ ⟨t,ht,et,rfl⟩
  refine ⟨c*t,Nat.mul_pos hc ht,?_,Nat.mul_assoc _ _ _⟩
  have e := et.of_dvd (Nat.mul_dvd_mul_left (width b) d)
  simpa using ec.mul e

private def Hit (b : Bool) (A N : ℕ) : Prop :=
  ∃ k r : ℕ, 0 < k ∧ 0 < r ∧ k ≡ 1 [MOD 2*N] ∧
    r % 2 = (if b then 1 else 0) ∧
    T (2*(A*k)) ≤ 2*(A*r) ∧ Accept (A*k) (4*(A*r))

private theorem crt {b : Bool} {N k r : ℕ} (pn : 0 < N) (on' : N%2 = 1)
    (pk : 0 < k) (ek : k ≡ 1 [MOD 2*N])
    (par : r % 2 = (if b then 1 else 0)) :
    ∃ c, r+k < c ∧ c ≡ 1 [MOD width b * N] ∧
        c ≡ r [MOD 2*k] := by
  have unit : N.Coprime (2*k) := by
    have hk : k.Coprime N :=
      (ek.of_mul_left 2).gcd_eq.trans (Nat.gcd_one_left _)
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr on')).mul_right hk.symm
  obtain ⟨z,hn,hk⟩ := Nat.chineseRemainder unit 1 r
  let c := z + N*(2*k)*(r+k+1)
  have big : r+k < c := by
    have p : 1 ≤ N*(2*k) := Nat.mul_pos pn (by omega)
    have u := Nat.mul_le_mul_right (r+k+1) p
    unfold c
    omega
  have e : c ≡ z [MOD N*(2*k)] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have cn : c ≡ 1 [MOD N] := (e.of_mul_right _).trans hn
  have ck : c ≡ r [MOD 2*k] := (e.of_mul_left _).trans hk
  refine ⟨c,big,?_,ck⟩
  cases b with
  | false => simpa [width] using cn
  | true =>
    have c2 : c ≡ 1 [MOD 2] := (ck.of_mul_right k).trans (show r ≡ 1 [MOD 2] from par)
    have unit2 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr on')
    exact (Nat.modEq_and_modEq_iff_modEq_mul unit2).mp ⟨c2,cn⟩

private theorem residue {b : Bool} {c k r t : ℕ}
    (par : r % 2 = (if b then 1 else 0))
    (ck : c ≡ r [MOD 2*k]) (et : t ≡ 1 [MOD width b * k]) :
    r ≡ c*t [MOD 2*k] := by
  apply Nat.ModEq.symm
  apply (ck.mul_right t).trans
  cases b with
  | true => simpa [width] using et.mul_left r
  | false =>
    have he : t ≡ 1 [MOD k] := by simpa [width] using et
    have hr : 2 ∣ r := Nat.dvd_of_mod_eq_zero par
    obtain ⟨u,rfl⟩ := hr
    have ee : 2*t ≡ 2*1 [MOD 2*k] := he.mul_left' 2
    simpa only [Nat.mul_right_comm 2 u t,Nat.mul_one] using ee.mul_right u

private theorem continued {A k r c t : ℕ} (pa : 0 < A) (pk : 0 < k)
    (big : r+k < c) (pt : 0 < t)
    (er : r ≡ c*t [MOD 2*k]) (late : T (2*(A*k)) ≤ 2*(A*r))
    (hit : Accept (A*k) (4*(A*r))) :
    A*k < A*c*t ∧ Good (members [4*(A*c*t),4*(A*k),2,1]) := by
  have le : c ≤ c*t := by simpa using Nat.mul_le_mul_left c (show 1 ≤ t from pt)
  rw [Nat.mul_assoc A c t]
  refine ⟨Nat.mul_lt_mul_of_pos_left (by omega) pa,?_⟩
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_exists_eq_add (show r ≤ c*t by omega)).mp er
  have eq : 4*(A*(c*t)) = 4*(A*r)+8*(A*k)*u := by rw [hu];ring
  rw [eq]
  exact (repeat_add (Nat.mul_pos pa pk) (show Start (A*k) ≤ 4*(A*r) by
    unfold Start
    omega) u).mpr hit

private structure State (b : Bool) (A N : ℕ) where
  a : ℕ
  n : ℕ
  pa : 0 < a
  pn : 0 < n
  odd : n % 2 = 1
  root : a ∈ carrier b A N
  dvd : N ∣ n

/-- If no infinite clique exists, any prescribed initial carrier has a
    refined carrier on which no row has a hit of the requested parity. -/
private theorem terminal_all (none : ¬∃ ξ, Compatible ξ) (b : Bool)
    {A N : ℕ} (pa : 0<A) (pn : 0<N) (on' : N % 2 = 1) :
    ∃ D M, 0<D ∧ 0<M ∧ M%2=1 ∧ D ∈ carrier b A N ∧ N ∣ M ∧ ∀ B ∈ carrier b D M, ¬Hit b B M := by
  classical
  by_contra bad
  let C : State b A N → Set ℕ := fun s => carrier b s.a s.n
  let first : State b A N :=
    ⟨A,N,pa,pn,on',⟨1,by decide,Nat.ModEq.rfl,(Nat.mul_one _).symm⟩,dvd_refl N⟩
  apply none
  apply nested first C
  intro old
  have ex : ∃ B ∈ C old, Hit b B old.n := by
    by_contra missing
    exact bad ⟨old.a,old.n,old.pa,old.pn,old.odd,old.root,old.dvd,
      fun B h e => missing ⟨B,h,e⟩⟩
  obtain ⟨B,hB,hitB⟩ := ex
  have pB : 0 < B := by
    obtain ⟨v,pv,_,e⟩ := hB
    rw [e]
    exact Nat.mul_pos old.pa pv
  let s : State b A N := ⟨B,old.n,pB,old.pn,old.odd,
    refines old.root old.dvd hB,old.dvd⟩
  have restr : C s ⊆ C old := refines hB (dvd_refl old.n)
  obtain ⟨k,r,pk,_,ek,par,late,hit⟩ := (show Hit b s.a s.n from hitB)
  obtain ⟨c,big,cn,ck⟩ := crt s.pn s.odd pk ek par
  have pc : 0 < c := by omega
  have ok : k%2 = 1 := ek.of_mul_right s.n
  have odd : (s.n*k)%2 = 1 := by rw [Nat.mul_mod,s.odd,ok]
  have sub : s.n ∣ s.n*k := dvd_mul_right _ _
  have ac : s.a*c ∈ C s := ⟨c,pc,cn,rfl⟩
  let z : State b A N := ⟨s.a*c,s.n*k,Nat.mul_pos s.pa pc,Nat.mul_pos s.pn pk,odd,
      refines s.root s.dvd ac,dvd_trans s.dvd sub⟩
  have ec : k ≡ 1 [MOD width b * s.n] := by
    apply ek.of_dvd
    cases b <;> simp [width]
  refine ⟨(s.a*k,z), restr ⟨k,pk,ec,rfl⟩, Nat.mul_pos s.pa pk,
    Set.Subset.trans (refines ac sub) restr, ?_⟩
  rintro _ ⟨t,pt,et,rfl⟩
  have dk : width b * k ∣ width b * (s.n*k) :=
    Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  exact continued s.pa pk big pt (residue par ck (et.of_dvd dk)) late hit

private theorem terminal (none : ¬∃ ξ, Compatible ξ) (b : Bool)
    {A N : ℕ} (pa : 0<A) (pn : 0<N) (on' : N % 2 = 1) :
    ∃ D M, 0<D ∧ 0<M ∧ M%2=1 ∧ D ∈ carrier b A N ∧ N ∣ M ∧ ¬Hit b D M := by
  obtain ⟨D,M,pd,pm,om,hd,dm,no⟩ := terminal_all none b pa pn on'
  exact ⟨D,M,pd,pm,om,hd,dm,no D ⟨1,by decide,Nat.ModEq.rfl,(Nat.mul_one _).symm⟩⟩


private def Blank (D M : ℕ) : Prop :=
  ∀ k r : ℕ, 0<k → 0<r → k ≡ 1 [MOD 2*M] →
    T (2*(D*k)) ≤ 2*(D*r) → ¬Accept (D*k) (4*(D*r))

private theorem blank_of_misses {D M : ℕ}
    (ev : ¬Hit false D M) (od : ¬Hit true D M) : Blank D M := by
  intro k r pk pr ek late hit
  by_cases hr : r%2=1
  · exact od ⟨k,r,pk,pr,ek,hr,late,hit⟩
  exact ev ⟨k,r,pk,pr,ek,by change r%2=0;omega,late,hit⟩

private theorem blank_mul {D M v P : ℕ} (prior : Blank D M)
    (pv : 0 < v) (em : v ≡ 1 [MOD 2*M]) (dm : M∣P) : Blank (D*v) P := by
  intro k r pk pr ek late hit
  have ec : v*k ≡ 1 [MOD 2*M] := by
    simpa using em.mul (ek.of_dvd (Nat.mul_dvd_mul_left 2 dm))
  apply prior (v*k) (v*r) (Nat.mul_pos pv pk) (Nat.mul_pos pv pr) ec
  · rwa [←Nat.mul_assoc D v k,←Nat.mul_assoc D v r]
  rwa [←Nat.mul_assoc D v k,←Nat.mul_assoc D v r]

/-- A single odd multiplier works at all scales in an arbitrary finite list. -/
private theorem finite_blank (none : ¬∃ ξ, Compatible ξ) {B N : ℕ} (pb : 0<B)
    (pn : 0<N) (on' : N%2=1) (ev : ∀ Z ∈ carrier false B N, ¬Hit false Z N)
    (S : Finset ℕ) (ad : ∀ d∈S, 0<d ∧ d ≡ 1 [MOD N]) :
    ∃ u M, 0<u ∧ 0<M ∧ M%2=1 ∧ u ≡ 1 [MOD 2*N] ∧ N∣M ∧
      ∀ d∈S, Blank (B*d*u) M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,N,by decide,pn,on',Nat.ModEq.rfl,dvd_refl _,by simp⟩
  | @insert d S _ ih =>
    obtain ⟨u,P,pu,pp,op,eu,np,old⟩ := ih (fun z hz => ad z (Finset.mem_insert_of_mem hz))
    obtain ⟨pd,ed⟩ := ad d (Finset.mem_insert_self _ _)
    have base : 0<B*d*u := Nat.mul_pos (Nat.mul_pos pb pd) pu
    obtain ⟨D,M,_,pm,om,⟨v,pv,ep,eq⟩,dm,od⟩ := terminal none true base pp op
    have en : v ≡ 1 [MOD 2*N] := ep.of_dvd (Nat.mul_dvd_mul_left 2 np)
    have uv : u*v ≡ 1 [MOD 2*N] := by simpa using eu.mul en
    have nm := dvd_trans np dm
    refine ⟨u*v,M,Nat.mul_pos pu pv,pm,om,uv,nm,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with jd|prev
    · subst j
      apply blank_of_misses
      · have cond : B*d*(u*v) ∈ carrier false B N := by
          refine ⟨d*(u*v),Nat.mul_pos pd (Nat.mul_pos pu pv),?_,Nat.mul_assoc _ _ _⟩
          simpa [width] using ed.mul (uv.of_mul_left 2)
        rintro ⟨k,r,pk,pr,ek,par,late,hit⟩
        exact ev _ cond ⟨k,r,pk,pr,ek.of_dvd (Nat.mul_dvd_mul_left 2 nm),par,late,hit⟩
      rw [←Nat.mul_assoc,←eq]
      exact od
    rw [←Nat.mul_assoc]
    exact blank_mul (old j prev) pv ep dm

/-- At one refinement the whole late lattice contains no simultaneous
    acceptance. The odd pass preserves the exclusion from the even pass. -/
theorem empty_lattice (none : ¬∃ ξ, Compatible ξ)
    {A N : ℕ} (pa : 0<A) (pn : 0<N) (on' : N%2=1) :
    ∃ D M, 0<D ∧ 0<M ∧ M%2=1 ∧ (∃ v, 0<v ∧ v ≡ 1 [MOD N] ∧ D=A*v) ∧ N∣M ∧
      ∀ k r : ℕ, 0<k → 0<r → k ≡ 1 [MOD 2*M] →
        T (2*(D*k)) ≤ 2*(D*r) → ¬Accept (D*k) (4*(D*r)) := by
  obtain ⟨B,L,pb,pl,ol,hb,dl,ev⟩ := terminal none false pa pn on'
  obtain ⟨D,M,pd,pm,om,hd,dm,od⟩ := terminal none true pb pl ol
  have hd' : ∃ v, 0<v ∧ v ≡ 1 [MOD N] ∧ D=A*v := by
    have vd : D ∈ carrier false B L := by
      obtain ⟨v,pv,hv,d⟩ := hd
      exact ⟨v,pv,by simpa [width] using (show v ≡ 1 [MOD L] from hv.of_mul_left 2),d⟩
    simpa [carrier,width] using refines hb dl vd
  refine ⟨D,M,pd,pm,om,hd',dvd_trans dl dm,?_⟩
  intro k r pk pr ek late hit
  by_cases hr : r%2=1
  · exact od ⟨k,r,pk,pr,ek,hr,late,hit⟩
  obtain ⟨v,pv,hv,eq⟩ := hd
  have ec : v*k ≡ 1 [MOD 2*L] := by
    simpa [width] using hv.mul (ek.of_dvd (Nat.mul_dvd_mul_left 2 dm))
  apply ev
  refine ⟨v*k,v*r,Nat.mul_pos pv pk,Nat.mul_pos pv pr,ec,?_,?_,?_⟩
  · rw [Nat.mul_mod,show r%2=0 by omega,Nat.mul_zero]
    rfl
  · rw [←Nat.mul_assoc B v k,←Nat.mul_assoc B v r,←eq]
    exact late
  rw [←Nat.mul_assoc B v k,←Nat.mul_assoc B v r,←eq]
  exact hit

private theorem reversed_tail {L : Set Pos} (law : IsPSet L) {D M : ℕ}
    (pd : 0<D) (no : Blank D M) :
    ∀ k r : ℕ, 0<k → 0<r → k ≡ 1 [MOD 2*M] →
      T (2*(D*k)) ≤ 2*(D*r) →
      (E L (2*(D*k)) (2*(D*r)) ↔ PairWindow.pair k r ∉ L) := by
  intro k r pk pr ek late
  have opp : ¬(PairWindow.pair (D*k) (D*r) ∈ L ↔ E L (2*(D*k)) (2*(D*r))) := by
    intro e
    rcases (either_lift law (Nat.mul_pos pd pk) late).mpr e with h|h
    · exact no k r pk pr ek late h
    apply no k (r+k) pk (by omega) ek
    · rw [Nat.mul_add]
      omega
    rw [Nat.mul_add]
    exact h
  have scale : PairWindow.pair (D*k) (D*r) ∈ L ↔ PairWindow.pair k r ∈ L :=
    BacherScaling.scale_iff pd law (PairWindow.pair k r)
  rw [scale] at opp
  tauto


/-- Original game statement. No infinitely compatible additions to the
    seed 1,2 implies exact reversal on an entire scaled progression. -/
theorem reversal {L : Set Pos} (law : IsPSet L) (none : ¬∃ ξ, Compatible ξ)
    {A N : ℕ} (pa : 0<A) (pn : 0<N) (on' : N%2=1) :
    ∃ D M, 0<D ∧ 0<M ∧ M%2=1 ∧ (∃ v, 0<v ∧ v ≡ 1 [MOD N] ∧ D=A*v) ∧ N∣M ∧
      ∀ k r : ℕ, 0<k → 0<r → k ≡ 1 [MOD 2*M] →
        T (2*(D*k)) ≤ 2*(D*r) →
        (E L (2*(D*k)) (2*(D*r)) ↔ PairWindow.pair k r ∉ L) := by
  obtain ⟨D,M,pd,pm,om,hd,dm,no⟩ := empty_lattice none pa pn on'
  exact ⟨D,M,pd,pm,om,hd,dm,reversed_tail law pd no⟩

#print axioms empty_lattice
#print axioms reversal

private theorem pair_period {L : Set Pos} (law : IsPSet L) {k r : ℕ}
    (pk : 0 < k) (pr : 0 < r) (j : ℕ) :
    PairWindow.pair k (r+2*k*j) ∈ L ↔ PairWindow.pair k r ∈ L := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,show r+(2*k*j+2*k)=r+2*k*j+k+k by omega,
      PairWindow.swap,PairWindow.subtract law _ _ (by omega) pk,
      PairWindow.subtract law _ _ (by omega) pk,PairWindow.swap,not_not,ih]

/-- No phase occurs in the formulation of the underlying goal. -/
def Family : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 2 < f i) ∧
    ∀ i j, i < j → Good (members [f j,f i,2,1])

private theorem no_phase (h : ¬Family) : ¬∃ ξ, Compatible ξ := by
  rintro ⟨_,f,inc,big,_,ok⟩
  exact h ⟨f,inc,big,ok⟩

open Multiset

/-- The assertion uses only two ordinary positions in the same game.
    The fourth heap is the positive representative 4D(r+2k(Dk+1)).
    We allow every positive r, including multiples of k. -/
def Reversed (L : Set Pos) (D M : ℕ) : Prop :=
  ∀ k r : ℕ, 0 < k → 0 < r → k ≡ 1 [MOD 2*M] →
    (4*(D*(r+2*k*(D*k+1))) ::ₘ 4*(D*k) ::ₘ 2 ::ₘ 1 ::ₘ 0 ∈ L ↔
     k ::ₘ r ::ₘ 0 ∉ L)


private theorem explicit_reversal {L : Set Pos} (law : IsPSet L) {D M : ℕ}
    (pd : 0<D) (blank : Blank D M) : Reversed L D M := by
  have opp := reversed_tail law pd blank
  intro k r pk pr ek
  have bound := crosses (Nat.mul_pos pd pk) (show D*k < D*k+1 by omega)
  have late : T (2*(D*k)) ≤ 2*(D*(r+2*k*(D*k+1))) := by
    rw [show D*(r+2*k*(D*k+1)) = D*r + 2*(D*k)*(D*k+1) by ring]
    omega
  have eq := opp k (r+2*k*(D*k+1)) pk (by omega) ek late
  rw [pair_period law pk pr] at eq
  unfold E P at eq
  rw [←Nat.mul_assoc 2 2,←Nat.mul_assoc 2 2] at eq
  exact eq

/-- Exact complement at every residue on a progression, including the
    option of prescribing an initial integer base and odd modulus. -/
theorem progression {L : Set Pos} (law : IsPSet L) (h : ¬Family)
    {A N : ℕ} (pa : 0 < A) (pn : 0 < N) (on' : N%2=1) :
    ∃ D M, 0<D ∧ 0<M ∧ M%2=1 ∧ (∃ v, 0<v ∧ v ≡ 1 [MOD N] ∧ D=A*v) ∧
      N∣M ∧ Reversed L D M := by
  obtain ⟨D,M,pd,pm,om,hd,dm,opp⟩ := reversal law (no_phase h) pa pn on'
  refine ⟨D,M,pd,pm,om,hd,dm,?_⟩
  intro k r pk pr ek
  have bound := crosses (Nat.mul_pos pd pk) (show D*k < D*k+1 by omega)
  have late : T (2*(D*k)) ≤ 2*(D*(r+2*k*(D*k+1))) := by
    rw [show D*(r+2*k*(D*k+1)) = D*r + 2*(D*k)*(D*k+1) by ring]
    omega
  have eq := opp k (r+2*k*(D*k+1)) pk (by omega) ek late
  rw [pair_period law pk pr] at eq
  unfold E P at eq
  rw [←Nat.mul_assoc 2 2,←Nat.mul_assoc 2 2] at eq
  exact eq

/-- Strengthening from the earlier zero-phase criterion. The exceptional
    base can also exclude every aligned lift, with no condition on k. -/
theorem obstruction {L : Set Pos} (law : IsPSet L) (h : ¬Family) :
    ∃ D M, 0<D ∧ 0<M ∧ M%2=1 ∧ Reversed L D M ∧
      ∀ k : ℕ, 0 < k → 8*(D*k)*(D*k+1) ::ₘ 4*(D*k) ::ₘ 2 ::ₘ 1 ::ₘ 0 ∉ L := by
  have hn : ¬Compatible zeroPhase := fun e => no_phase h ⟨_,e⟩
  rw [zero_iff] at hn
  push Not at hn
  obtain ⟨A,pa,miss⟩ := hn
  obtain ⟨D,M,pd,pm,om,⟨v,_,_,hv⟩,_,all⟩ :=
    progression law h pa (by decide : 0<1) (by decide)
  refine ⟨D,M,pd,pm,om,all,?_⟩
  intro k pk
  have d : A ∣ D*k := by rw [hv,Nat.mul_assoc]; exact dvd_mul_right _ _
  have ne := miss (D*k) (Nat.mul_pos pd pk) d
  rw [aligned_tail law (Nat.mul_pos pd pk) (show D*k < D*k+1 by omega)] at ne
  unfold E P at ne
  rw [←Nat.mul_assoc 2 2,show 2*(4*(D*k)*(D*k+1))=8*(D*k)*(D*k+1) by ring] at ne
  exact ne

/-- One matching pair of late game bits on every progression suffices. -/
theorem family_of_no_reversal {L : Set Pos} (law : IsPSet L)
    (hit : ∀ D M : ℕ, 0 < D → 0 < M → M%2=1 → ¬Reversed L D M) : Family := by
  by_contra bad
  obtain ⟨D,M,pd,pm,om,opp,_⟩ := obstruction law bad
  exact hit D M pd pm om opp

#print axioms progression
#print axioms obstruction
#print axioms family_of_no_reversal

/-- Under the negative hypothesis, one fixed progression of multipliers
    supplies arbitrarily many simultaneous exact reversals. The choice
    of u and M is shared by the whole finite set S. -/
theorem simultaneous {L : Set Pos} (law : IsPSet L) (h : ¬Family) :
    ∃ B N, 0<B ∧ 0<N ∧ N%2=1 ∧
      (∀ k : ℕ, 0<k → 8*(B*k)*(B*k+1) ::ₘ 4*(B*k) ::ₘ 2 ::ₘ 1 ::ₘ 0 ∉ L) ∧
      ∀ S : Finset ℕ, (∀ d∈S, 0<d ∧ d ≡ 1 [MOD N]) →
        ∃ u M, 0<u ∧ 0<M ∧ M%2=1 ∧ u ≡ 1 [MOD 2*N] ∧ N∣M ∧
          ∀ d∈S, Reversed L (B*d*u) M := by
  obtain ⟨A,_,pa,_,_,_,miss⟩ := obstruction law h
  obtain ⟨B,N,pb,pn,on',⟨v,pv,_,hv⟩,_,ev⟩ :=
    terminal_all (no_phase h) false pa (by decide : 0<1) (by decide)
  refine ⟨B,N,pb,pn,on',?_,?_⟩
  · intro k pk
    rw [hv,Nat.mul_assoc A v k]
    exact miss (v*k) (Nat.mul_pos pv pk)
  intro S ad
  obtain ⟨u,M,pu,pm,om,eu,nm,all⟩ := finite_blank (no_phase h) pb pn on' ev S ad
  refine ⟨u,M,pu,pm,om,eu,nm,?_⟩
  intro d hd
  exact explicit_reversal law (Nat.mul_pos (Nat.mul_pos pb (ad d hd).1) pu) (all d hd)

/-- The common geometric ratio has exactly one factor of two, and can
    be fixed before the desired number of levels is specified. -/
theorem towers {L : Set Pos} (law : IsPSet L) (h : ¬Family) :
    ∃ B c, 0<B ∧ 0<c ∧ c%2=1 ∧
      (∀ k : ℕ, 0<k → 8*(B*k)*(B*k+1) ::ₘ 4*(B*k) ::ₘ 2 ::ₘ 1 ::ₘ 0 ∉ L) ∧
      ∀ t : ℕ, ∃ u M, 0<u ∧ u%2=1 ∧ 0<M ∧ M%2=1 ∧
        ∀ j : ℕ, j ≤ t → Reversed L (B*(2*c)^j*u) M := by
  obtain ⟨B,N,pb,_,on',miss,all⟩ := simultaneous law h
  obtain ⟨a,ha⟩ := Nat.odd_iff.mpr on'
  let c := 2*(a*(a+1))+1
  have pc : 0<c := by unfold c;omega
  have oc : c%2=1 := by unfold c;omega
  have eq : 2*c=N*N+1 := by rw [ha];unfold c;ring
  have e : 2*c ≡ 1 [MOD N] := by rw [eq];exact Nat.ModEq.modulus_mul_add
  refine ⟨B,c,pb,pc,oc,miss,?_⟩
  intro t
  let S := (Finset.range (t+1)).image (fun j => (2*c)^j)
  have ad : ∀ d∈S, 0<d ∧ d ≡ 1 [MOD N] := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    refine ⟨Nat.pow_pos (by omega),?_⟩
    simpa using e.pow j
  obtain ⟨u,M,pu,pm,om,eu,_,family⟩ := all S ad
  refine ⟨u,M,pu,eu.of_mul_right N,pm,om,?_⟩
  intro j hj
  exact family _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)

#print axioms simultaneous
#print axioms towers
end BCert.Row12.Progression
