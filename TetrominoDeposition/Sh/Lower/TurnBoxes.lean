/-
Le Chen. Transfer a tie with a common site at half-time to a first change of colour on
each sufficiently large box. Book, Chapter 20. The split of the scheduled keys follows
Cell.IncrementPricesEarly, with the unit-reward search.
-/
module

public import TetrominoDeposition.Sh.Lower.TurnEvent
public import TetrominoDeposition.Sh.Lower.Board
public import TetrominoDeposition.Sh.Lower.BoardMeet
public import Mathlib.Order.Filter.AtTopBot.Interval

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell.Competition (letters letters_split schedule_exists schedule_join)

/-- A launch exactly at the half-time cut belongs to the common continuation.
The first change is on the later word and so occurs strictly after that cut. -/
lemma turn_in_boxes {Ω : Type*} (hd : MoveDuality) {N : Ω → Counts} {ω : Ω}
    (hn : good (N ω)) {n : ℕ} (hy : 1 ≤ n) {t : Time} {a : ℤ}
    (he : anchorMeet N t n ω) (ha : anchorDiff N t n ω = a) :
    ∀ᶠ q : ℕ in atTop, ∃ p, isTurn (Finset.Icc (-q : ℤ) q) n a (t/2) t (N ω) full p := by
  obtain ⟨i,hi,hj⟩ := (anchorMeet_iff (N := N) (ω := ω) hn t n).mp he
  have hy' : 1 ≤ (n:ℤ) := by exact_mod_cast hy
  have ha' : anchorScore N t 0 0 ω = anchorScore N t 0 n ω + (a:ℝ) := by
    unfold anchorDiff at ha
    exact (sub_eq_iff_eq_add.mp ha).trans (add_comm _ _)
  have hr := half_le_time t
  have hq : Tendsto (fun q : ℕ => Finset.Icc (-q : ℤ) q) atTop atTop := Finset.tendsto_Icc_neg
  filter_upwards [hq.eventually (board_eventually hd hn hr 0 0),
    hq.eventually (board_eventually hd hn hr n a),
    hq.eventually (fold_eventually hd hn (t/2) i),
    hq.eventually (fold_eventually hd hn t 0),
    hq.eventually (fold_eventually hd hn t n)] with q hL hR hmid h₀ h₁
  obtain ⟨J,hJ,_⟩ := schedule_exists hn.1 (t/2) t (Finset.Icc (-q : ℤ) q)
  obtain ⟨K,hK,_⟩ := schedule_exists hn.1 0 (t/2) (Finset.Icc (-q : ℤ) q)
  have hs := schedule_join hn.1 hr hJ hK
  have hm : read (letters full K) i = Contacts.continuation (N ω) (t/2) i := hmid K hK
  have hu : read (letters full J ++ letters full K) 0 = anchorScore N t 0 0 ω := by
    have g : letters full (J ++ K) = letters full J ++ letters full K := by
      simp only [letters,List.map_append]
    rw [← g]
    exact h₀ _ hs
  have hmeet : meetWord n a (letters full J) (letters full K) := by
    dsimp only [meetWord]
    rw [contest_eq,hL _ hJ,hR _ hJ,hu]
    refine ⟨i,?_,?_⟩
    · change best 1 (N ω) full (t/2) t i 0 + ((0:ℝ):WithBot ℝ) +
        (read (letters full K) i : WithBot ℝ) = ↑(anchorScore N t 0 0 ω)
      rw [WithBot.coe_zero,add_zero,hm]
      exact hi
    · change best 1 (N ω) full (t/2) t i n + ((a:ℝ):WithBot ℝ) +
        (read (letters full K) i : WithBot ℝ) = ↑(anchorScore N t 0 0 ω)
      rw [hm,add_right_comm,hj,← WithBot.coe_add,← ha']
  obtain ⟨C,z',D,e,ht⟩ := first_turn hy' hmeet
  obtain ⟨U,W,rfl,eU,eW⟩ := List.map_eq_append_iff.1 e
  obtain ⟨z,V,rfl,ez,eV⟩ := List.map_eq_cons_iff.1 eW
  rw [List.append_assoc,List.cons_append] at hs
  have el : letters full (V ++ K) = D ++ letters full K := by
    rw [letters,List.map_append]
    exact congrArg (· ++ _) eV
  refine ⟨(U,z,V ++ K),hs,⟨?_,?_⟩,
    (hJ.valid hn.1 (List.mem_append_right _ List.mem_cons_self)).1.1⟩
  · change turned n a (letters full U) (z.1,full z) (letters full (V ++ K))
    rw [el,show letters full U = C from eU,show (z.1,full z) = z' from ez]
    exact ht
  · change flatTie n a (letters full U ++ (z.1,full z)::letters full (V ++ K))
    rw [← letters_split full (U,z,V ++ K)]
    have g₀ : read (letters full (U ++ z :: (V ++ K))) 0 = anchorScore N t 0 0 ω := h₀ _ hs
    have g₁ : read (letters full (U ++ z :: (V ++ K))) n = anchorScore N t 0 n ω := h₁ _ hs
    exact g₀.trans (ha'.trans (congrArg (· + (a:ℝ)) g₁).symm)

end TetrominoDeposition.Sh.Lower
