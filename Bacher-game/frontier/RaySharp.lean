import RayAdmission

/- Exact thresholds. The final five transient disagreements for the isolated
   triple are all hidden by one of the two required pair tests. -/
namespace BCert.EvenRay
open PairWindow (pair pair_same)

variable {L : Set Pos} {n : ℕ}

private theorem exact_start {f : ℕ → Prop} {s t : ℕ}
    (per : ∀ n>s, f (n+t) ↔ f n)
    (gap : ¬(f (s+t) ↔ f s))
    (least : ∀ p, (∃ N, ∀ n≥N, f (n+p) ↔ f n) ↔ t ∣ p)
    (N p : ℕ) (hp : 0<p) :
    (∀ n≥N, f (n+p) ↔ f n) ↔ s<N ∧ t ∣ p := by
  constructor
  · intro h
    refine ⟨?_,(least p).mp ⟨N,h⟩⟩
    by_contra! le
    have y := per (s+p) (by omega)
    rw [show s+p+t=s+t+p by omega] at y
    exact gap ((h (s+t) (by omega)).symm.trans (y.trans (h s le)))
  · rintro ⟨hs,k,rfl⟩ n hn
    clear hp
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,per _ (by omega)]
      exact ih

theorem exact_triple_start (law : IsPSet L) (N p : ℕ) (hp : 0<p) :
    (∀ n≥N, triple L 14 19 (n+p) ↔ triple L 14 19 n) ↔ 397<N ∧ 160 ∣ p := by
  refine exact_start (f:=triple L 14 19) (s:=397) (t:=160)
    (fun _ h => clock1419 law h) ?_ (least_triple law) N p hp
  rw [fourteen_nineteen law (by decide : 0<397+160),fourteen_nineteen law (by decide : 0<397)]
  decide

private theorem prim {u v : ℕ} (g : u.Coprime v) : PairWindow.primitive u v := by
  intro c d e
  have h := Nat.dvd_gcd d e
  rw [g.gcd_eq_one] at h
  exact Nat.eq_one_of_dvd_one h

private theorem edge (law : IsPSet L) :
    pair 23 14 ∈ L ∧ pair 27 19 ∈ L ∧ pair 4 14 ∉ L ∧ pair 12 19 ∉ L ∧
      pair 17 19 ∉ L ∧ pair 5 14 ∉ L := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨a,b,h,c,d,e⟩ := PairWindow.certificate law 1 (by decide) 23 14
      (by decide) (by decide) (prim (by decide))
    apply e.mpr
    simp [PairWindow.flag]
    omega
  · obtain ⟨a,b,h,c,d,e⟩ := PairWindow.certificate law 1 (by decide) 27 19
      (by decide) (by decide) (prim (by decide))
    apply e.mpr
    simp [PairWindow.flag]
    omega
  · obtain ⟨a,b,h,c,d,e⟩ := PairWindow.certificate law 2 (by decide) 2 7
      (by decide) (by decide) (prim (by decide))
    intro h'
    have z := e.mp h'
    simp [PairWindow.flag] at z
    omega
  · obtain ⟨a,b,h,c,d,e⟩ := PairWindow.certificate law 1 (by decide) 12 19
      (by decide) (by decide) (prim (by decide))
    intro h'
    have z := e.mp h'
    simp [PairWindow.flag] at z
    omega
  · obtain ⟨a,b,h,c,d,e⟩ := PairWindow.certificate law 1 (by decide) 17 19
      (by decide) (by decide) (prim (by decide))
    intro h'
    have z := e.mp h'
    simp [PairWindow.flag] at z
    omega
  · obtain ⟨a,b,h,c,d,e⟩ := PairWindow.certificate law 1 (by decide) 5 14
      (by decide) (by decide) (prim (by decide))
    intro h'
    have z := e.mp h'
    simp [PairWindow.flag] at z
    omega

private theorem early (low : 332≤n) (high : n<398) :
    mark1419 (n+21280) = mark1419 n ∨ n=340 ∨ n=354 ∨ n=359 ∨ n=378 ∨ n=397 := by
  have ok : (List.range' 332 66).all (fun x =>
      (mark1419 (x+21280) == mark1419 x) ||
        decide (x=340 ∨ x=354 ∨ x=359 ∨ x=378 ∨ x=397)) = true := by decide +kernel
  have item := List.all_eq_true.mp ok n (memRange low high)
  simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using item

private theorem transient (law : IsPSet L) (low : 332≤n) (high : n<398)
    (p : pair n 19 ∈ L) (q : pair n 14 ∈ L) :
    mark1419 (n+21280) = mark1419 n := by
  obtain ⟨_,_,a,b,c,d⟩ := edge law
  rcases early low high with same|rfl|rfl|rfl|rfl|rfl
  · exact same
  · exact False.elim (a ((pair_same law (by decide : 0<14) (by decide : 0<340)
        (by decide : 0<4) (by decide)).mp q))
  · exact False.elim (b ((pair_same law (by decide : 0<19) (by decide : 0<354)
        (by decide : 0<12) (by decide)).mp p))
  · exact False.elim (c ((pair_same law (by decide : 0<19) (by decide : 0<359)
        (by decide : 0<17) (by decide)).mp p))
  · exact False.elim (PairWindow.diag law 14 (by decide)
        ((pair_same law (by decide : 0<14) (by decide : 0<378)
        (by decide : 0<14) (by decide)).mp q))
  · exact False.elim (d ((pair_same law (by decide : 0<14) (by decide : 0<397)
        (by decide : 0<5) (by decide)).mp q))

theorem early_full_clock (hn : 332≤n) :
    Good (members [n+21280,19,14]) ↔ Good (members [n,19,14]) := by
  by_cases hi : 398≤n
  · exact full_clock hi
  obtain ⟨L,law⟩ := exists_game
  rw [admission1419 law (by omega : 19<n+21280), admission1419 law (by omega : 19<n),
    pair_same law (by decide : 0<19) (by omega : 0<n+21280) (by omega : 0<n)
      (by unfold Nat.ModEq; omega),
    pair_same law (by decide : 0<14) (by omega : 0<n+21280) (by omega : 0<n)
      (by unfold Nat.ModEq; omega),
    fourteen_nineteen law (by omega : 0<n+21280), fourteen_nineteen law (by omega : 0<n)]
  constructor
  · rintro ⟨p,q,h⟩
    exact ⟨p,q,(transient law hn (by omega) p q).symm.trans h⟩
  · rintro ⟨p,q,h⟩
    exact ⟨p,q,(transient law hn (by omega) p q).trans h⟩

theorem exact_full_start (N p : ℕ) (hp : 0<p) :
    (∀ n≥N, Good (members [n+p,19,14]) ↔ Good (members [n,19,14])) ↔
      331<N ∧ 21280 ∣ p := by
  refine exact_start (f:=fun x => Good (members [x,19,14])) (s:=331) (t:=21280)
    (fun _ h => early_full_clock h) ?_ least_full N p hp
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨a,b,_⟩ := edge law
  intro e
  have y : Good (members [331+21280,19,14]) := by
    refine (admission1419 law (by decide : 19<331+21280)).mpr ⟨?_,?_,?_⟩
    · exact (pair_same law (by decide : 0<19) (by decide : 0<331+21280)
        (by decide : 0<27) (by decide)).mpr b
    · exact (pair_same law (by decide : 0<14) (by decide : 0<331+21280)
        (by decide : 0<23) (by decide)).mpr a
    · exact (fourteen_nineteen law (by decide : 0<331+21280)).mpr (by decide)
  have z := ((admission1419 law (by decide : 19<331)).mp (e.mp y)).2.2
  exact (by decide : mark1419 331 ≠ true) ((fourteen_nineteen law (by decide : 0<331)).mp z)

#print axioms exact_triple_start
#print axioms early_full_clock
#print axioms exact_full_start
end BCert.EvenRay
