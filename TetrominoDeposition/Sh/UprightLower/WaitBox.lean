/- Le Chen. I6. Adapted from Sh/Lower/WaitBox. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Delete
public import TetrominoDeposition.Sh.UprightLower.TieDef
public import TetrominoDeposition.Sh.UprightLower.Board
public import TetrominoDeposition.Cell.FieldContact

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

namespace TetrominoDeposition.Sh.Upright.Ties.WaitBox

open Graphical Contacts
open Cell (fieldOf point_le_iff decomposition)
open Cell.Competition (Value Letter letters schedule schedule_exists sletters_key
  fsplit_of_schedule fsplit launchAt)

variable {m : Counts} {s t Δ : Time} {n a : ℤ} {Λ : Finset ℤ}

/-- The stream split in the test is the one from the two scheduled words.
For the surviving launch, retain its stream as well as its site. -/
private lemma words (hn : good m) (hst : s ≤ t)
    (h : waitTie Λ n a Δ t (fieldOf m full) s) :
    ∃ J K, schedule m Λ s t J ∧ schedule m Λ 0 s K ∧
      brush n a (letters full J) (letters full K) ∧
      fieldOf m full ∈ launchAt s Δ (contest n (price a) (letters full J)).cut := by
  obtain ⟨p,hs,hb,w,hw,hsites,ht⟩ := h
  have hreg : ∀ e : Bool, regular (fun i => fieldOf m full (i,e)) := fun e =>
    ((decomposition m hn.1 full).2 e).1
  have hw' := (hs.1.1 w).1 (List.mem_append_right _ hw)
  have hpt := fun v => point_le_iff (t := v) (hreg w.1.2) hw'.2
  have hl : fieldOf m full ∈ launchAt s Δ (cutOf n a p.1) := by
    refine ⟨w.1,hsites,lt_of_le_of_lt (not_lt.1 fun g => ?_) ((hpt s).1 (hs.2.2 w hw).le)⟩
    exact absurd ht (not_lt.2 ((hpt (s-Δ)).2 g))
  obtain ⟨J,hJ,_⟩ := schedule_exists hn.1 s t Λ
  obtain ⟨K,hK,hf⟩ := fsplit_of_schedule hn.1 hst full hJ
  have hp : fsplit (fieldOf m full) Λ s t p :=
    ⟨hs.1,hs.2.1,fun z hz => (hs.2.2 z hz).le⟩
  have ep := hp.unique hf
  unfold cutOf at hl
  simp only [ep,sletters_key] at hb hl
  exact ⟨J,K,hJ,hK,hb,hl⟩

/-- The two joint arrivals differ by 3/4, and the rest profile
realizes its maximum at one of them. -/
def Edge (P : ℤ → Value × Value) (i : ℤ) (H : Profile ℝ) : Prop :=
  ∃ l r : ℝ, max (P i).1 (P i).2 = ↑l ∧
    max (P (i+1)).1 (P (i+1)).2 = ↑r ∧ |l-r| = 3/4 ∧
    ∀ j, max (P j).1 (P j).2 + (H j : Value) ≤
      ((max (l+H i) (r+H (i+1)) : ℝ) : Value)

private lemma edge {U V : List Letter} {P : ℤ → Value × Value}
    (h : brush n a U V)
    (hp : ∀ j, ((contest n (price a) U).original.left j,(contest n (price a) U).original.right j) = P j) :
    let i := (contest n (price a) U).cut
    Opposite (P i) (P (i+1)) ∧ Edge P i (read V) := by
  let i := (contest n (price a) U).cut
  obtain ⟨l,r,hl,hL,hr,hR,hd,hb⟩ := h
  constructor
  · change Opposite (P i) (P (i+1))
    rw [← hp i,← hp (i+1)]
    exact Or.inl ⟨fun g => WithBot.coe_ne_bot (hl.symm.trans g),hL,hR⟩
  · refine ⟨l,r,?_,?_,hd,fun j => ?_⟩
    · rw [← hp]
      exact (max_eq_left hL).trans hl
    · rw [← hp]
      exact (max_eq_right hR.le).trans hr
    · rw [← hp j]
      exact hb j

/-- Both arrival boards stabilize on all input sites simultaneously. -/
lemma eventually_edge (hd : MoveDuality) (hn : good m) (hst : s ≤ t) (n a : ℤ) (Δ : Time) :
    ∀ᶠ Λ : Finset ℤ in atTop, waitTie Λ n a Δ t (fieldOf m full) s →
      ∃ i, Opposite (priced m t s [(0,0)] [(n,0)] a i) (priced m t s [(0,0)] [(n,0)] a (i+1)) ∧
        fieldOf m full ∈ launchAt s Δ i ∧
        ∃ K, schedule m Λ 0 s K ∧
          Edge (priced m t s [(0,0)] [(n,0)] a) i (read (letters full K)) := by
  filter_upwards [board_eventually hd hn hst 0 0,board_eventually hd hn hst n (price a)] with Λ hl hr
  intro h
  obtain ⟨J,K,hJ,hK,hb,hw⟩ := words hn hst h
  have boards (j : ℤ) :
      ((contest n (price a) (letters full J)).original.left j,
       (contest n (price a) (letters full J)).original.right j) =
        priced m t s [(0,0)] [(n,0)] a j := by
    rw [contest_eq,hl _ hJ,hr _ hJ]
    simp [priced,Contacts.arrival,price]
  exact ⟨_,(edge hb boards).1,hw,K,hK,(edge hb boards).2⟩

end TetrominoDeposition.Sh.Upright.Ties.WaitBox
