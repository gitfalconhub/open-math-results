import MoreRead

/-!
Two adjacent 48-edge intervals cannot both have fourteen changes.
The first part sets up an implication from a low western cost to two
specified blanks. The second part shows the cost of these blanks.
-/
namespace BCert.Row12.Neighbors.Six.Extra.More
open Window Pay
variable {L : Set Pos} {k a N t j : ℕ}

private theorem pair (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+8≤N) (md : a%4=3) (ht : k/3-1≤t) :
    2≤cost L k t a ∨ 2≤cost L k t (a+4) := by
  rcases tr.pair law (by omega : 21≤a+2) (by omega) (by omega) with p|q
  · exact .inl (slot tr law lo (by omega) md ht (by decide : 3≤4) (p t ht).2.1)
  rw [show a+2+4=a+4+2 by omega] at q
  exact .inr (slot tr law (by omega) fit (by omega) ht (by decide : 3≤4) (q t ht).2.1)

private theorem extra (tr : Tracks L k N) (law : IsPSet L)
    (lo : 19≤a) (fit : a+48≤N) (md : a%4=3) (ht : k/3-1≤t)
    (first : 2≤cost L k t a) (hj : j<6) (later : 4≤cost L k t (a+4+8*j)) :
    16≤changes (Travel.sample L k t) a 48 := by
  have inner := pairs (n:=j) tr law (by omega : 19≤a+4) (by omega) (by omega) ht
  have tail := pairs (n:=5-j) tr law (by omega : 19≤a+4+8*j+4) (by omega) (by omega) ht
  have h := glue first (glue inner (glue later tail))
  rwa [show 4+(8*j+(4+8*(5-j)))=48 by omega,
    show 2+(2*j+(4+2*(5-j)))=16 by omega] at h

theorem west (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t)
    (first : 2≤cost L k t a) (credit : Credit L k (a+18))
    (small : ¬16≤changes (Travel.sample L k t) a 48) :
    ¬2≤cost L k t (a+36) ∧ ¬2≤cost L k t (a+44) := by
  have tr := h.tracks
  have force : 2≤cost L k t (a+32) := by
    by_contra blank
    rcases mark87 h law fit md ht with m|m|m
    · have n := mark79 h law fit md ht
      have p := (pair tr law (by omega : 19≤a+28) (by omega) (by omega) ht).resolve_right blank
      have left := odd (n:=3) tr law (by omega) (by omega) (by omega) ht first
        (by decide : 2<3) m
      have right := odd (n:=3) tr law (by omega) (by omega) (by omega) ht n
        (by decide : 0<3) p
      exact small (glue left right)
    · exact blank m
    exact small (extra tr law (by omega) (by omega) (by omega) ht first (by decide : 3<6) m)
  have left := credited (n:=4) tr law (by omega) (by omega) (by omega) ht first
    (by decide : 2+2≤4) credit
  constructor
  · intro last
    exact small (glue left (odd (n:=2) tr law (by omega) (by omega) (by omega) ht force
      (by decide : 0<2) last))
  intro last
  exact small (glue left (odd (n:=2) tr law (by omega) (by omega) (by omega) ht force
    (by decide : 1<2) last))

theorem east (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t)
    (first : 2≤cost L k t (a+48)) (credit : Credit L k (a+58))
    (blanks : ¬2≤cost L k t (a+36) ∧ ¬2≤cost L k t (a+44)) :
    16≤changes (Travel.sample L k t) (a+48) 48 := by
  have tr := h.tracks
  have one := ((mark107 h law fit md ht).resolve_left blanks.1).resolve_left blanks.2
  have two := ((mark111 h law fit md ht).resolve_left blanks.1).resolve_left blanks.2
  rcases two with x|x
  · have left := odd (n:=1) tr law (by omega) (by omega) (by omega) ht first
      (by decide : 0<1) one
    have right := credited (n:=5) tr law (by omega) (by omega) (by omega) ht x
      (by decide : 0+2≤5) credit
    exact glue left right
  exact extra tr law (by omega) (by omega) (by omega) ht first (by decide : 0<6) x

#print axioms west
#print axioms east
end BCert.Row12.Neighbors.Six.Extra.More
