import GateReturn

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {m p j t s : Nat}

theorem EdgeZone.reverseRun (Q : EdgeZone L m p) (R : Laws L)
    (hi : 2*t≤p) (span : j≤t) (zero : quiet (control L m p) j t)
    (hit : returnBit L m p t) : returnBit L m p j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : j=t
    · rwa [eq]
    apply ih (t-1) (by omega) (by omega) (by omega)
      (fun u l h => zero u l (by omega))
    apply Q.backOne R (by omega) (zero _ (by omega) (by omega))
    rwa [show t-1+1=t by omega]

theorem EdgeZone.persist (Q : EdgeZone L m p) (R : Laws L)
    (hi : 2*t≤p) (zero : quiet (control L m p) j t)
    (hit : returnBit L m p t) (on : flat L m p j) :
    streak (flat L m p) j t := by
  have g := Q.idx
  have h := Q.big
  intro s lo up
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases eq : j=s
    · rwa [←eq]
    have l := ih (s-1) (by omega) (by omega) (by omega)
    have b := Q.reverseRun R hi (by omega : s-1≤t)
      (fun x a b => zero x (by omega) b) hit
    have z := Q.ahead R (by omega) l b (zero _ (by omega) (by omega))
    rwa [show s-1+1=s by omega] at z

#print axioms EdgeZone.reverseRun
#print axioms EdgeZone.persist
end BCert.Advance.Fast
