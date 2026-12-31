/-
Le Chen. Square IV.2. The original-path motion, range and price estimates after shifting the
cut. Book, Chapter 20. Both faces of an observation time, including an endpoint, are allowed.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Transport

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (nearTime nearSite time_mono)
open Cell (AxisZ)

variable {d : Data} {z : Cut} {X : AxisZ} {n : Counts} {a b c : Layer}
  {p : History} {v r K Z δ η B W H R L : ℝ}

lemma site_real (p : History) (a : Layer) (s : ℝ) (y : ℤ) :
    ((carry (-s) (-y) p).site (moveLayer (-s) a) : ℝ) = (p.site a:ℝ) - y := by
  rw [carry_site,Int.cast_add,Int.cast_neg,sub_eq_add_neg]

lemma site_difference (p : History) (a b : Layer) (s : ℝ) (y : ℤ) :
    ((carry (-s) (-y) p).site (moveLayer (-s) b) : ℝ) -
      (carry (-s) (-y) p).site (moveLayer (-s) a) = (p.site b:ℝ) - p.site a := by
  rw [site_real,site_real]; ring

lemma window_on (hp : path n (pre d.T) (post 0) p) (h : CommonShell.Window d z R a) :
    p.On none a :=
  on_path hp h.1.1 h.2

lemma transfer_long (hn : good n) (hX : RegularAxis X) (h : View (origin d z) z.2 X n)
    (hr : 0 < r) (hw : 0 ≤ W) (hb : 0 ≤ B) (ready : CommonShell.Ready d z r H)
    (run : Variables.Square.LongPaths X none v r W B 56 K L δ η (d.n^H)) :
    CommonShell.Long d n z v W B r K (L+1) δ η := by
  intro A hA p hp
  rintro ⟨c,hc,hvisit⟩
  let s := origin d z
  let p' := carry (-s) (-z.2) p
  obtain ⟨hp,u,⟨i,hi,hu⟩,hv⟩ := hp
  have hp' := h.outward last_time.le hp
  have begin_site : p'.start + z.2 = A.site i := by
    unfold p'; rw [carry_start,neg_add_cancel_right,hi]
  have score : Vacancy.maximum n d.T A - B ≤ A.offer i + p'.anchorReward := by
    rw [History.anchorReward_eq hp'.1]
    change _ ≤ A.offer i + pay p'
    unfold p'
    rw [carry_pay,← hu]
    linarith only [hv.2]
  have hx : nearSite (d.n^H) p'.start := by
    rw [eq_sub_of_add_eq begin_site]
    exact sub_site (ready.2.2.2 A hA i)
  have vc : Variables.Visit p' none (56*r) (K*W) := by
    refine ⟨_,carry_on_layer (-s) (-z.2) (window_on hp hc),
      le_trans (window_near hc) (by linarith),?_⟩
    unfold nearSite p'
    rwa [site_real]
  have hctrl := apply_long ready run hp' (offered hn h i hp' begin_site score v) hx vc
  constructor
  · intro a ha
    have he := hctrl.1 _ (carry_on_layer (-s) (-z.2) (window_on hp ha)) (window_near ha)
    unfold nearSite at he
    rw [site_real] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw)
  · intro a b ha hb' hab
    have ha' := carry_on_layer (-s) (-z.2) (window_on hp ha)
    have hb'' := carry_on_layer (-s) (-z.2) (window_on hp hb')
    have hab' := (moveLayer_le (s := -s)).mpr hab
    obtain ⟨hcost,hmove⟩ := hctrl.2 _ _ ha' hb'' hab' (window_near ha) (window_near hb')
    rw [History.anchorCost_eq (Variables.cut_valid (cuttingPlanarity X hX).1
      hp'.1 ha' hb'' hab'),carry_restrict,carry_price] at hcost
    refine ⟨hcost.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb),?_⟩
    intro ht
    rw [← site_difference p a b s z.2]
    exact hmove ((elapsed_move (-s) a b).le.trans ht)

end TetrominoDeposition.Sh.AnchorShell
