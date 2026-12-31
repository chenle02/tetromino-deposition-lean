/-
Le Chen. Restrict the lower estimate to any ordered pair of layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Frame

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

abbrev elapsed (a b : Layer) : ℝ := time b - time a
abbrev jump (p : History) (a b : Layer) : ℝ :=
  (p.site b : ℝ) - p.site a
abbrev fare (D : Setup) (p : History) (a b : Layer) :=
  (p.restrict a b).cost D.v

lemma on_middle (ha : p.On o a) (hb : p.On o b)
    (hd : IsLayer o d) (had : a ≤ d) (hdb : d ≤ b) : p.On o d :=
  ⟨hd,ha.2.1.trans had,hdb.trans hb.2.2⟩

lemma fits_sub (fit : Fits p T R)
    (ha : p.On o a) (hb : p.On o b) : Fits (p.restrict a b) T R := by
  refine ⟨fit.1.trans (time_mono ha.2.1),(time_mono hb.2.2).trans fit.2.1,?_⟩
  exact (sub_le_sub (time_mono hb.2.2) (time_mono ha.2.1)).trans fit.2.2

lemma fits_mono (fit : Fits p T R) (h : R ≤ M) : Fits p T M :=
  ⟨(neg_le_neg h).trans fit.1,fit.2.1.trans h,fit.2.2⟩

lemma cost_three (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) (v : ℝ) :
    p.cost v = (p.restrict p.first a).cost v + (p.restrict a b).cost v +
      (p.restrict b p.last).cost v := by
  rw [cost_split hc hp hb v,
    cut_cost hc hp (on_first hp) ha hb ha.2.1 hab v]

namespace Frame
variable (f : Frame D j X T A) (hp : p.Valid X o)
  (t : Fits p T (A^D.N*T)) (box : Framed D T A o p)
include f hp t box

lemma slice (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    (1-D.ε)*D.F.Φ (elapsed a b) (jump p a b) - A^3*D.S.B T ≤ fare D p a b := by
  have ht := fits_sub t ha hb
  have h := f.lower o (p.restrict a b) (cut_valid f.cut hp ha hb hab) ht.1 ht.2.1 ht.2.2
    (cut_box f.cut hp ha hb box)
  have he : (p.restrict a b).finish = p.site b :=
    cut_site f.cut hp ha hb ⟨hab,le_rfl⟩
  rw [he] at h
  have h0 := f.hA0
  have hB := f.hB
  exact (sub_le_sub_left (mul_le_of_le_one_right (by positivity)
    (toll_one f.ht1 D.phys.decay_pos ht.2.2)) _).trans h

lemma slice_floor (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    -(A^3*D.S.B T) ≤ fare D p a b := by
  have h := f.slice hp t box ha hb hab
  have hi := mul_nonneg (show 0 ≤ 1-D.ε by linarith [D.half])
    (D.shape.nonneg (elapsed a b) (jump p a b) (sub_nonneg.mpr (time_mono hab)))
  linarith only [h,hi]

lemma slice_ceiling (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    fare D p a b ≤ p.cost D.v + 2*(A^3*D.S.B T) := by
  rw [cost_three f.cut hp ha hb hab]
  have h₁ := f.slice_floor hp t box (on_first hp) ha ha.2.1
  have h₂ := f.slice_floor hp t box hb (on_last hp) hb.2.2
  unfold fare at *
  linarith only [h₁,h₂]

end Frame

end TetrominoDeposition.Shells.Variables
