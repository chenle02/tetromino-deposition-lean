/-
Le Chen. Joint measurability on a fixed layer and on all layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SeeMaximum
public import TetrominoDeposition.Shells.Diameter.WideProbe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

lemma LayerRead.inside {c : AxisZ → Layer} (hc : LayerRead c) (a b : Layer) :
    MeasurableSet {X | c X ∈ Icc a b} :=
  ((layer_const a).le hc).inter (hc.le (layer_const b))

lemma LayerRead.ordinary {c : AxisZ → Layer} (hc : LayerRead c) :
    MeasurableSet {X | IsLayer none (c X)} := by
  simp only [IsLayer,ne_eq,not_true_eq_false,false_and,or_false,ofPred_or]
  exact (hc.eq (layer_before hc.1)).union (hc.eq (layer_after hc.1))

lemma see_wide_at (a T b w : ℝ) {c : AxisZ → Layer} (hc : LayerRead c) (l : Layout m)
    (hY : Measurable Y) (hr : Measurable r) :
    Visible Y (fun x => WideAt a T b w (c (Y x)) l (r x) (Y x)) := by
  simp only [wide_at_iff]
  refine Visible.and (Visible.of_meas ((hc.ordinary.inter
    (hc.inside (before a) (after (a+T)))).preimage hY)) ?_
  refine Visible.maximum hY hr fun s hs => Visible.score hY hr fun p u hp hu =>
    Visible.and (Visible.of_meas (measurableSet_le (hs.sub hu) measurable_const)) ?_
  refine Visible.score hY hr fun q v hq hv =>
    Visible.and (Visible.of_meas (measurableSet_le (hs.sub hv) measurable_const)) ?_
  have hd := measurable_of_countable (fun i : ℤ × ℤ => |(i.1:ℝ) - i.2|)
  exact Visible.of_meas (measurableSet_lt measurable_const
    (hd.comp ((hp.site c hc).prodMk (hq.site c hc))))

lemma wide_at_joint (a T b w : ℝ) (c : Layer) (l : Layout m) :
    Joint (WideAt a T b w c l) :=
  Visible.joint (see_wide_at a T b w (layer_const c) l measurable_snd measurable_fst)

lemma wide_joint (a T b w : ℝ) (l : Layout m) : Joint (Wide a T b w l) := by
  apply Visible.joint
  have H : Visible Prod.snd (fun x : (Fin m → ℝ) × AxisZ => ∃ j,
      WideAt a T b w (probe (before a) (after (a+T)) j x.2) l x.1 x.2) :=
    Visible.ex fun j => see_wide_at a T b w (probe_read _ _ j) l measurable_snd measurable_fst
  exact H.congr fun _ hx => (wide_probe_iff hx).symm

end TetrominoDeposition.Shells.Diameter
