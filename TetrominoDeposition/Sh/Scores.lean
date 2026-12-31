/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Cell.FirstWinner

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}
variable {W : Window} {side : EndFixed} {i : ℤ}

lemma incoming (hn : good n) (b : Bits) (z : ℤ) (w : Window) (u : ℝ) :
    run ρ n b w.val.1 (fun x => u * x) w.val.2 z - u * z = score ρ n b z w .output u := by
  have M := run_max (ρ := ρ) (b := b) (s := w.val.1) (t := w.val.2) (y := z)
    hn (fun x => u * x)
  apply Eq.symm
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨x,v,cs,h,eq⟩ := M.1
    have hm : best ρ n b w.val.1 w.val.2 x z = ↑v := by
      refine (best_coe hn w.property).mpr ⟨⟨cs,h⟩,?_⟩
      rintro a ⟨l,hl⟩
      exact le_of_add_le_add_left ((M.2 ⟨x,a,l,hl,rfl⟩).trans eq.le)
    refine ⟨x-z,v,?_,?_⟩
    · simpa [EndFixed.start,EndFixed.finish] using hm
    · rw [eq]
      simp [EndFixed.start,EndFixed.finish]
      ring
  · rintro _ ⟨i,a,ha,rfl⟩
    obtain ⟨cs,hcs⟩ := ((best_coe hn w.property).mp ha).1
    simp only [EndFixed.start,EndFixed.finish] at *
    rw [mul_sub,← add_sub_assoc,add_comm a]
    exact sub_le_sub (M.2 ⟨z+i,a,cs,hcs,rfl⟩) le_rfl

def depth (n : Counts) (z : ℤ) (w : Window) (side : EndFixed) :=
  extent (seek side n {0} {-1,0,1} w.val.1 w.val.2 z)

lemma choice_bound (hn : good n) (he : exactDepth n) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (ha : best ρ n b W.val.1 W.val.2 (side.start z i) (side.finish z i) = ↑v) :
    |i| ≤ (depth n z W side : ℤ) ∧ v ≤ depth n z W side := by
  obtain ⟨cs,h⟩ := ((best_coe hn W.property).mp ha).1
  obtain ⟨_,hd,_,hv⟩ := (wordLaw ρ hρ).2 _ _ _ _ _ _ _ _ h
  obtain ⟨q,hq⟩ := h.1
  have hs := route_search (cell_fit b) hq side
  rw [pin_ends] at hs
  rw [abs_ends] at hd
  have hl : cs.length ≤ depth n z W side := (he _ _ _ _ _ W.property z _).mp hs
  exact ⟨hd.trans (by exact_mod_cast hl),hv.trans (by exact_mod_cast hl)⟩

lemma zero_offer (hn : good n) (hρ : ρ ∈ Icc (0 : ℝ) 1) (b : Bits)
    (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ) :
    ∃ a ∈ offers ρ n b z w side u, 0 ≤ a := by
  have h := best_self (b := b) (y := z) hρ hn w.property
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0 : ℝ)).trans_le h))
  rw [← hv,← WithBot.coe_zero,WithBot.coe_le_coe] at h
  refine ⟨v,⟨0,v,?_,?_⟩,h⟩
  · cases side <;> simpa [EndFixed.start,EndFixed.finish] using hv.symm
  · cases side <;> simp [EndFixed.start,EndFixed.finish]

lemma score_max (hn : good n) (he : exactDepth n) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (b : Bits) (z : ℤ) (w : Window) (side : EndFixed) (u : ℝ) :
    IsGreatest (offers ρ n b z w side u) (score ρ n b z w side u) := by
  obtain ⟨a,ha,_⟩ := zero_offer hn hρ b z w side u
  apply (show (offers ρ n b z w side u).Nonempty from ⟨a,ha⟩).isGreatest_csSup
  let d : ℤ := depth n z w side
  let f := fun i => (best ρ n b w.val.1 w.val.2 (side.start z i)
    (side.finish z i)).unbotD 0 + u * ((side.start z i : ℝ) - side.finish z i)
  apply ((finite_Icc (-d) d).image f).subset
  rintro _ ⟨i,v,hv,rfl⟩
  exact ⟨i,abs_le.mp (choice_bound (W := w) (side := side) hn he hρ hv).1,by simp [f,hv]⟩

lemma tilt_le (hn : good n) (he : exactDepth n) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (b : Bits) (z : ℤ) (w : Window) (side : EndFixed) (u v : ℝ) :
    score ρ n b z w side u - score ρ n b z w side v ≤ depth n z w side * |u-v| := by
  obtain ⟨i,a,ha,eq⟩ := (score_max hn he hρ b z w side u).1
  have hb := (score_max hn he hρ b z w side v).2
    (show a + v * ((side.start z i : ℝ) - side.finish z i) ∈ offers ρ n b z w side v
      from ⟨i,a,ha,rfl⟩)
  have hi := (choice_bound (W := w) (side := side) hn he hρ ha).1
  rw [← abs_ends side z i] at hi
  have hid : |(side.start z i : ℝ) - side.finish z i| ≤ depth n z w side := by exact_mod_cast hi
  rw [eq]
  refine (sub_le_sub_left hb _).trans ?_
  rw [add_sub_add_left_eq_sub,← sub_mul,mul_comm (depth n z w side : ℝ)]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hid (abs_nonneg _)

theorem scoreMaxima : ScoreMaxima := by
  intro ρ hρ n hn b z w u
  refine ⟨incoming hn b z w u,?_⟩
  intro he side
  have hm := score_max hn he hρ b z w side u
  obtain ⟨a,ha,hp⟩ := zero_offer hn hρ b z w side u
  refine ⟨hm,hp.trans (hm.2 ha),?_,?_⟩
  · obtain ⟨i,c,hc,eq⟩ := (score_max hn he hρ b z w side 0).1
    have hb := (choice_bound (W := w) (side := side) hn he hρ hc).2
    simp only [zero_mul,add_zero] at eq
    have hu := tilt_le hn he hρ b z w side u 0
    rw [sub_zero,eq] at hu
    change _ ≤ (1 + |u|) * (depth n z w side : ℝ)
    linarith
  · intro v
    rw [abs_sub_le_iff]
    exact ⟨tilt_le hn he hρ b z w side u v,by rw [abs_sub_comm u]; exact tilt_le hn he hρ b z w side v u⟩

end TetrominoDeposition.Sh
