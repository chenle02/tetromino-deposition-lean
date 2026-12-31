/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Bound the mean of the
strip score by comparing its two independent copies. Adapted from Cell.PhysicalConfinement
modules DriftTransfer, DriftGeometry, DriftComparison and DriftBound.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofCopies
public import TetrominoDeposition.Sh.UprightRatiosProofGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Gaussian
open scoped ENNReal

section

variable {Ω : Type*} {N : Ω → Counts} {t w : Time} {j : ℤ}
  {v₀ b c L C : ℝ}

def slabFlat (N : Ω → Counts) (w t : Time) (ω : Ω) (j : ℤ) : ℝ :=
  (laterScores w (sampleScores N (fun _ => Upright.M) ω) j (initialWindow t) .output 0).1

def slabZ (N : Ω → Counts) (w t : Time) (v₀ b : ℝ) (j : ℤ) (ω : Ω) : ℝ :=
  (slabFlat N w t ω j - (t:ℝ)*v₀) / b

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma slab_stats (hm : Clocks P N)
    (h : FlatStats P (Ratios.flatOrigin N t v₀ b) c L) :
    FlatStats P (slabZ N w t v₀ b j) c L := by
  have hs := ((field_split (bar_inputs hm) w).2.comp (observe_meas .output 0 t j).fst).trans
    (same_score (bar_inputs hm) .output 0 t j)
  have hz : IdentDistrib (slabZ N w t v₀ b j) (Ratios.flatOrigin N t v₀ b) P P :=
    hs.comp (show Measurable (fun x : ℝ => (x - (t:ℝ)*v₀)/b) by fun_prop)
  have hn := hz.comp (show Measurable (fun x : ℝ => max (-x) 0) by fun_prop)
  have h2 := hz.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
  obtain ⟨hi,hu,hl,hj,hv⟩ := h
  exact ⟨hz.integrable_iff.mpr hi,hz.integral_eq.trans_le hu,
    hl.trans_eq hn.integral_eq.symm,h2.integrable_iff.mpr hj,h2.integral_eq.trans_le hv⟩
lemma slab_osc (hm : Clocks P N) {n : ℕ}
    (ho : Moment P (fun ω => oscillation n j (Excess.gridFlat N t ω))
      1 C (Real.sqrt n)) :
    Integrable (fun ω => |oscillation n j (slabFlat N w t ω)|) P ∧
    (∫ ω, |oscillation n j (slabFlat N w t ω)| ∂P) ≤ C * Real.sqrt n := by
  have hread : Measurable (fun X : ScoreField => fun i => (observe .output 0 t i X).1) :=
    Measurable.of_eval fun i => (observe_meas .output 0 t i).fst
  have hid := ((field_split (bar_inputs hm) w).2.comp hread).comp (osc_read n j)
  obtain ⟨_,hi,hu⟩ := ho
  simp only [Real.rpow_one] at hi hu
  exact ⟨hid.integrable_iff.mpr hi,hid.integral_eq.trans_le hu⟩

end

section

variable {x y q : ℤ} {cs : List ℤ} {w t : Time}
lemma weight_le_slab {Ω : Type*} {N : Ω → Counts} {ω : Ω}
    (hg : good (N ω)) (hr : Route (N ω) Upright.M w y (Ioc w (w+t)) cs x q) :
    (q:ℝ) ≤ slabFlat N w t ω y := by
  have hu : 0 * (x:ℝ) + (q:ℝ) ≤
      flow realStep (N ω) Upright.M w (fun i => 0*(i:ℝ)) (w+t) y :=
    (profile_max hg (fun i => 0*(i:ℝ))).2 ⟨(cs,x,q),hr,rfl⟩
  change (q:ℝ) ≤ lineScore (N ω) Upright.M y (moveWindow w (initialWindow t)) .output 0
  rw [lineScore,incoming_eq,
    (tilted_incoming hg (moveWindow w (initialWindow t)).property 0).csSup_eq]
  simpa only [moveWindow, initialWindow, add_zero, zero_mul, zero_add, sub_zero] using hu

end

section

def spread {Ω : Type*} (N : Ω → Counts)
    (w t : Time) (z b ζ : ℝ) (ω : Ω) : ℝ :=
  |oscillation (stripRadius ζ b) ⌊z⌋ (slabFlat N w t ω)| / b

variable {Ω : Type*} {N : Ω → Counts} {w t : Time}
  {z z' b ζ v₀ K Y : ℝ}
lemma strip_comparison {ω : Ω} (hg : good (N ω))
    (hb : 0 < b) (hK : 0 < K) (hw : 1 < ζ*b^2)
    (hz : z' = z ∨ z' = z + (⌈9*ζ*b^2⌉ : ℤ))
    (hy : IsGreatest (physicalStripValues (N ω) Upright.M w t z' v₀ b ζ K) Y) :
    let Z := slabZ N w t v₀ b ⌊z⌋ ω
    (-K ≤ Y) ∧ Y ≤ Z + (spread N w t z b ζ ω + Z^2/K) := by
  intro Z
  refine ⟨hy.2 (mem_insert _ _),?_⟩
  have hD : 0 ≤ spread N w t z b ζ ω := by unfold spread; positivity
  rcases hy.1 with rfl|⟨x,y,q,cs,hr,hs,rfl⟩
  · exact (clipped_cost hK Z).trans
      (add_le_add le_rfl (le_add_of_nonneg_left hD))
  · obtain ⟨hl,hu⟩ := strip_inside hw hz (strip_start hr hs)
    have ho := SpatialOscillation.inside (slabFlat N w t ω) hl hu
    have he := (le_abs_self _).trans (ho.trans (le_abs_self _))
    have hq := weight_le_slab hg hr
    refine le_trans ?_ (add_le_add le_rfl (le_add_of_nonneg_right
      (show 0 ≤ Z^2/K by positivity)))
    unfold Z slabZ spread
    rw [← add_div, div_le_div_iff_of_pos_right hb]
    linarith only [hq,he]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma spread_bound {C : ℝ} (hm : Clocks P N)
    (hb : 0 < b) (hC : 0 < C) (hw : 1 < ζ*b^2)
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Endgame.Moment P (fun ω => oscillation n j (Excess.gridFlat N t ω))
        1 C (Real.sqrt n)) :
    Integrable (spread N w t z b ζ) P ∧
      (∫ ω, spread N w t z b ζ ω ∂P) ≤ C * Real.sqrt (16*ζ) := by
  obtain ⟨hn,hR⟩ := strip_radius hw
  obtain ⟨hi,he⟩ := slab_osc (w := w) hm (ho _ hn ⌊z⌋)
  refine ⟨hi.div_const b,?_⟩
  unfold spread
  rw [integral_div,div_le_iff₀ hb,mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact (Real.sqrt_le_sqrt hR).trans_eq (by rw [Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq hb.le])

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}
  {w t : Time} {v₀ z b ζ K c L C : ℝ} {Y Y' : Ω → ℝ}

lemma strip_mean_bound (hm : Clocks P N)
    (hb : 0 < b) (hK : 0 < K) (hw : 1 < ζ*b^2) (hc : 0 < c) (hC : 0 < C)
    (hsmall : C * Real.sqrt (16*ζ) + L/K ≤ c/4)
    (hstat : FlatStats P (Ratios.flatOrigin N t v₀ b) c L)
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Moment P (fun ω => oscillation n j (Excess.gridFlat N t ω))
        1 C (Real.sqrt n))
    (hmeas : Measurable Y)
    (hy : ∀ᵐ ω ∂P, IsGreatest
      (physicalStripValues (N ω) Upright.M w t z v₀ b ζ K) (Y ω))
    (hy' : ∀ᵐ ω ∂P, IsGreatest
      (physicalStripValues (N ω) Upright.M w t (z+(⌈9*ζ*b^2⌉:ℤ)) v₀ b ζ K) (Y' ω))
    (hi : IndepFun Y Y' P) (he : IdentDistrib Y Y' P P) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ -(c/4) := by
  let Z := slabZ N w t v₀ b ⌊z⌋
  let D := spread N w t z b ζ
  have hs : FlatStats P Z c L := slab_stats hm hstat
  have h2 := hs.2.2.2.1
  have hm2 := hs.2.2.2.2
  obtain ⟨hd,hd'⟩ := spread_bound (w := w) (z := z) hm hb hC hw ho
  refine copy_gain hc hK.le hmeas hi he hs (hd.add (h2.div_const K)) ?_ ?_
  · rw [integral_add' hd (h2.div_const K),integral_div]
    exact (add_le_add hd' (div_le_div_of_nonneg_right hm2 hK.le)).trans hsmall
  · filter_upwards [hy,hy',search_event hm] with ω h₁ h₂ hg
    have hD : 0 ≤ D ω := by unfold D spread; positivity
    have h := strip_comparison hg.1 hb hK hw (Or.inl rfl) h₁
    have h' := strip_comparison hg.1 hb hK hw (Or.inr rfl) h₂
    exact ⟨add_nonneg hD (div_nonneg (sq_nonneg _) hK.le),h.1,h.2,h'.2⟩

end

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
