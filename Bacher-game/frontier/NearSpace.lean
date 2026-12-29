import NearReturn

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near


theorem reverseRun (Q : Near L i p) (R : Laws L)
    (lo : 5≤j) (off : ¬shade L i p j) (hi : 2*t≤p) (span : j≤t)
    (zero : quiet (watch L i p) j t) (hit : returns L i p t) :
    returns L i p j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases eq : j=t
    · rwa [eq]
    apply ih (t-1) (by omega) (by omega) (by omega)
      (fun u l h => zero u l (by omega))
    apply Q.backOne R (by omega) (by omega)
      (Q.later R (by omega) (by omega) off) (zero _ (by omega) (by omega))
    rwa [show t-1+1=t by omega]

theorem persist (Q : Near L i p) (R : Laws L)
    (lo : 5≤j) (off : ¬shade L i p j) (hi : 2*t≤p)
    (zero : quiet (watch L i p) j t) (hit : returns L i p t)
    (on : mark L i p j) : streak (mark L i p) j t := by
  intro s l u
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases eq : j=s
    · rwa [←eq]
    have one := ih (s-1) (by omega) (by omega) (by omega)
    have b := Q.reverseRun R (by omega) (Q.later R (by omega) (by omega) off) hi
      (by omega : s-1≤t) (fun x a b => zero x (by omega) b) hit
    have z := Q.ahead R (by omega) (by omega) one b (zero _ (by omega) (by omega))
    rwa [show s-1+1=s by omega] at z

theorem noKeep (Q : Near L i p) (R : Laws L)
    (lo : 5≤j) (le : j≤r) (hi : 2*r≤p)
    (run : streak (mark L i p) j r) (dark : ¬beam L i (p+2) j) :
    ¬beam L i (p+2) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases eq : j=r
    · rwa [←eq]
    rw [Q.copy R (by omega) hi (run r le (Nat.le_refl _))]
    exact ih (r-1) (by omega) (by omega) (by omega) (fun u x y => run u x (by omega))

theorem buffer (Q : Near L i p) (R : Laws L)
    (left : spot L i p j) (right : spot L i p t)
    (lt : j<r) (hi : r+2≤t) (on : setAt L i (p+2) r) :
    ∃ u, j<u ∧ u<t-2 ∧ watch L i p u := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have eu := (Q.isolated R right).1
  have ej := (Q.isolated R left).2.2
  have up := right.2.1
  obtain ⟨lo,w,init,dark,_,one⟩ := left
  have current := Q.toTop.lit R (by omega) (by omega) on
  have trigger : returns L i p (t-2) := by
    have t0 := right.1
    unfold returns
    rw [show before i p (t-2)+2=before i p t-2 by unfold before;omega]
    exact Q.mixed R right
  apply Classical.byContradiction
  intro none
  have zero : quiet (watch L i p) j (t-2) := by
    intro u x y
    by_cases e : u=j
    · rwa [e]
    by_cases g : u=t-2
    · rwa [g]
    exact fun light => none ⟨u,by omega,by omega,light⟩
  have keep := Q.persist R (by omega) (Q.later R (by omega) (by omega) init)
    (by omega) zero trigger one
  exact Q.noKeep R (by omega) (by omega) (by omega)
    (fun u x y => keep u x (by omega)) dark current

theorem spacing (Q : Near L i p) (R : Laws L)
    (left : spot L i p j) (right : spot L i p t)
    (lt : j<r) (hi : r+2≤t) (on : setAt L i (p+2) r) : j+4≤t := by
  obtain ⟨u,x,y,_⟩ := Q.buffer R left right lt hi on
  omega

#print axioms reverseRun
#print axioms persist
#print axioms noKeep
#print axioms buffer
#print axioms spacing
end Near
end BCert.Advance.Fast
