import FourMask
namespace BCert.FourTail
open Multiset PairWindow
variable {L : Set BCert.Pos} {a b n : ℕ}

def triple (L : Set BCert.Pos) (a b n : ℕ) : Prop :=
  n ::ₘ b ::ₘ a ::ₘ 0 ∈ L

abbrev F (L : Set BCert.Pos) := triple L 4

theorem options (law : BCert.IsPSet L) (ha : 0<a) (hb : a < b) (hn : b < n) :
    triple L a b n ↔ ¬ triple L a (b-a) n ∧ ¬ triple L a b (n-a) ∧
      ¬ triple L a b (n-b) := by
  have pp : ∀ u ∈ [n,b,a], 0<u := by simp;omega
  have nb : n≠b := by omega
  have na : n≠a := by omega
  have ba : b≠a := by omega
  have E : children [n,b,a] = [[n-b,b,a],[n-a,b,a],[b-a,n,a]] := by
    simp [children,picks,play,max_eq_left hn.le, min_eq_right hn.le, max_eq_left hb.le,
      min_eq_right hb.le,max_eq_left (show a≤n by omega),min_eq_right (show a≤n by omega),
      nb,na,ba]
  have H := law (↑[n,b,a])
  simp only [move_iff _ pp,E,List.mem_cons,List.not_mem_nil,or_false] at H
  change (↑[n,b,a] : BCert.Pos) ∈ L ↔ _
  rw [H]
  have swap : (↑[b-a,n,a] : BCert.Pos) = n ::ₘ (b-a) ::ₘ a ::ₘ 0 :=
    cons_swap (b-a) n (a ::ₘ (0 : BCert.Pos))
  constructor
  · intro q
    exact ⟨fun h => q _ ⟨_,.inr (.inr rfl),swap⟩ h,
      q _ ⟨_,.inr (.inl rfl),rfl⟩,q _ ⟨_,.inl rfl,rfl⟩⟩
  · rintro ⟨p,q,r⟩ _ ⟨t,dt,rfl⟩
    rcases dt with rfl|rfl|rfl
    · exact r
    · exact q
    · rw [swap]; exact p

theorem pair_four (law : BCert.IsPSet L) (hn : 0<n) :
    pair 4 n ∈ L ↔ n%8<4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=1
    · subst n
      have P := BacherTriple.even_ratio_pair law (by decide : 0<1)
        (by decide : 0<4) (by decide)
      rw [PairWindow.swap]
      exact iff_of_true (by simpa [BacherTriple.du,pair] using P) (by decide)
    by_cases f : n=2
    · subst n
      rw [PairWindow.swap,Two.pair_two law (by decide)]
      decide
    by_cases g : n=3
    · subst n
      rw [show 4=1+3 by decide, PairWindow.subtract law 1 3 (by decide) (by decide)]
      have no : pair 1 3 ∉ L := by
        intro p
        have v : 3%2=0 := (PairWindow.scaled_pair law (by decide : 0<1)
          (by decide : 0<3)).mp (by simpa using p)
        contradiction
      exact iff_of_true no (by decide)
    by_cases h : n=4
    · subst n
      exact iff_of_false (PairWindow.diag law _ (by decide)) (by decide)
    have u : pair 4 n ∈ L ↔ pair 4 (n-4) ∉ L := by
      have sub := PairWindow.subtract law (n-4) 4 (by omega) (by decide)
      rwa [Nat.sub_add_cancel (by omega),PairWindow.swap n 4,PairWindow.swap (n-4) 4] at sub
    rw [u,show (pair 4 (n-4) ∉ L) ↔ ¬ ((n-4)%8<4) from not_congr (ih _ (by omega) (by omega))]
    omega

theorem one (law : BCert.IsPSet L) : Mask (F L 1) 1 0 := by
  have key (n : ℕ) (hn : 0<n) : F L 1 n ↔ n%8=0 ∨ n%8=2 := by
    have E : n ::ₘ 1 ::ₘ 4 ::ₘ (0 : BCert.Pos) = BacherTriple.tri 1 4 n := by
      rw [cons_swap n 1,cons_swap n 4]
    unfold F triple
    rw [E,BacherTriple.triple_outcome law (by decide : 0<4) hn]
    change (4%2=1 ∧ n%2=1) ∨ (4%2=0 ∧ n%2=0 ∧ pair 4 n ∈ L) ↔ _
    rw [pair_four law hn]
    omega
  constructor <;> refine ⟨1, fun n hn en => ?_⟩ <;> rw [key n hn,en] <;> decide

theorem three (law : BCert.IsPSet L) : ∃ r, r%2=0 ∧ Mask (F L 3) 3 r := by
  let W := triple L 3 1
  have row : Row 3 (F L 3) W := by
    intro n hn
    have eq (x : ℕ) : F L 3 x = triple L 3 4 x := by
      unfold F triple
      rw [cons_swap 3 4]
    rw [eq,eq,eq,options law (by decide) (by decide) (by omega)]
    change (¬W n ∧ ¬triple L 3 4 (n-3) ∧ ¬triple L 3 4 (n-4)) ↔ _
    exact and_congr Iff.rfl and_comm
  have key (n : ℕ) (hn : 0<n) : W n ↔ n%2=1 := by
    have E : n ::ₘ 1 ::ₘ 3 ::ₘ (0 : BCert.Pos) = BacherTriple.tri 1 3 n := by
      rw [cons_swap n 1,cons_swap n 3]
    unfold W triple
    rw [E,BacherTriple.triple_outcome law (by decide : 0<3) hn]
    omega
  have ban (r : ℕ) (hr : r%2=1) : On (F L 3) r False := by
    apply row.ban
    exact ⟨1,fun n hn en => iff_true_intro ((key n hn).mpr (by omega))⟩
  have free (r : ℕ) (hr : r%2=0) : On W r False :=
    ⟨1,fun n hn en => iff_false_intro (fun v => by have := (key n hn).mp v;omega)⟩
  rcases row.stable (free 0 (by decide)) (ban 5 (by decide)) (by decide) with
    ⟨v0,v4⟩ | ⟨v0,v4⟩ <;>
    rcases row.stable (free 2 (by decide)) (ban 7 (by decide)) (by decide) with
      ⟨v2,v6⟩ | ⟨v2,v6⟩
  · exact ⟨2,by decide,v2,ban _ (by decide),v0.eq (by decide),ban _ (by decide),
      v6.eq (by decide),v4.eq (by decide),ban _ (by decide)⟩
  · exact ⟨0,by decide,v0,ban _ (by decide),v6.eq (by decide),ban _ (by decide),
      v4.eq (by decide),v2.eq (by decide),ban _ (by decide)⟩
  · exact ⟨4,by decide,v4,ban _ (by decide),v2.eq (by decide),ban _ (by decide),
      v0.eq (by decide),v6.eq (by decide),ban _ (by decide)⟩
  · exact ⟨6,by decide,v6,ban _ (by decide),v4.eq (by decide),ban _ (by decide),
      v2.eq (by decide),v0.eq (by decide),ban _ (by decide)⟩

theorem shape (law : BCert.IsPSet L) (hb : b%2=1) :
    ∃ r, r%2=(b/4)%2 ∧ Mask (F L b) b r := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases e : b=1
    · subst b
      exact ⟨0,rfl,one law⟩
    by_cases f : b=3
    · subst b
      exact three law
    obtain ⟨r,hr,m⟩ := ih (b-4) (by omega) (by omega)
    have row : Row b (F L b) (F L (b-4)) := fun _ hn =>
      options law (by decide) (by omega) (by omega)
    have changePhase : b/4=(b-4)/4+1 := by
      obtain ⟨x,hx⟩ : ∃ x, b=x+4 := ⟨b-4,by omega⟩
      rw [hx,Nat.add_sub_cancel,Nat.add_div_right _ (by decide)]
    rcases step row (by omega) hb m with h | h
    · exact ⟨_,by omega,h⟩
    · exact ⟨_,by omega,h⟩

end BCert.FourTail
