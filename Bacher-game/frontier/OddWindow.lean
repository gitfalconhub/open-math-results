import OddMiddle

/- Detecting any late odd hit needs just a window of length 2b.
   This part requires neither coprimality nor a preceding parity law. -/
namespace BCert.OddRow
open EvenRay (triple options)
variable {L : Set Pos} {a b J : ℕ}

def Seed (L : Set Pos) (a b J : ℕ) : Prop :=
  ∃ n>J, n%2=1 ∧ triple L a b n

def Window (L : Set Pos) (a b J : ℕ) : Prop :=
  ∃ n>J, n≤J+2*b ∧ n%2=1 ∧ triple L a b n

/-- Wherever the previous odd vertices are all absent, the even values
    are the Boolean complement of the internal-move row. -/
theorem opposite (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (lt : a<b)
    {x : ℕ} (hx : J+b<x) (ex : x%2=0)
    (zero : ∀ y>J, y<x → y%2=1 → ¬triple L a b y) :
    triple L a b x ↔ ¬triple L a (b-a) x := by
  rw [options law (by omega : 0<a) lt (by omega : b<x),
    and_iff_left (And.intro (zero (x-a) (by omega) (by omega) (by omega))
      (zero (x-b) (by omega) (by omega) (by omega)))]

theorem seed_window (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (lt : a<b) :
    Seed L a b J ↔ Window L a b J := by
  classical
  constructor
  · intro hh
    unfold Seed at hh
    let n := Nat.find hh
    obtain ⟨hn,on',yes⟩ := show J<n ∧ n%2=1 ∧ triple L a b n from Nat.find_spec hh
    refine ⟨n,hn,?_,on',yes⟩
    by_contra! high
    have zero (r : ℕ) (hr : J<r) (low : r<n) (odd : r%2=1) (hit : triple L a b r) :
        False := by
      have le : n≤r := Nat.find_min' hh ⟨hr,odd,hit⟩
      omega
    have no := (options law (by omega : 0<a) lt (by omega : b<n)).mp yes
    have forced (x : ℕ) (hx : J+b<x) (small : x<n) (ev : x%2=0)
        (absent : ¬triple L a b x) : triple L a (b-a) x := by
      by_contra nope
      exact absent ((opposite law oa ob lt hx ev (fun r hr l => zero r hr (by omega))).mpr nope)
    have u := forced (n-b) (by omega) (by omega) (by omega) no.2.2
    have v := forced (n-a) (by omega) (by omega) (by omega) no.2.1
    apply excludeD law (by omega : 0<b-a) (by omega : 0<n-b) u
    rwa [show n-b+(b-a)=n-a by omega]
  · rintro ⟨n,hn,_,odd,yes⟩
    exact ⟨n,hn,odd,yes⟩

theorem fallback (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (lt : a<b)
    (miss : ¬Window L a b J) {n : ℕ} (hn : J+b<n) :
    triple L a b n ↔ n%2=0 ∧ ¬triple L a (b-a) n := by
  have zero (r : ℕ) (hr : J<r) (odd : r%2=1) (yes : triple L a b r) : False :=
    miss ((seed_window law oa ob lt).mp ⟨r,hr,odd,yes⟩)
  by_cases ev : n%2=0
  · rw [and_iff_right ev]
    exact opposite law oa ob lt hn ev (fun r hr _ => zero r hr)
  · exact iff_of_false (zero n (by omega) (by omega)) (fun h => ev h.1)

#print axioms seed_window
#print axioms fallback
end BCert.OddRow
