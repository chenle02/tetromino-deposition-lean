/-
Le Chen. L:mix-a61: the two upper bounds for the scores of the segments
in a band of k panels, and the bound for one high score at the scale r. Both use E:mix-64
only. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SharedLaunch.Moment
public import TetrominoDeposition.Shells.Common.PanelProof
public import TetrominoDeposition.Shells.Common.GainMass
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Shells.AxisShift.Closure
import TetrominoDeposition.Shells.ClockLaw.Closure
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.SharedLaunch

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Common
open FreeScores (flat speed₀)

universe v

lemma film_clocks {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    Diameter.ClockLaw (filmLaw X) := by
  have := X.prob
  exact clockLawSupply axisShift.{v} X.α S X.law X.N X.B X.clocks

lemma film_cut {Y : AxisZ} (h : RegularAxis Y) : Cutting Y := (lineInput.{0}.2.1 Y h).1

/-- In a band of k panels no score exceeds C k A_s, and a displacement of at least d k A_s² costs
at least four times as much, off probability exp(-A k). -/
theorem uniform_limits (h : UniformFreeScores.{v}) (A : ℝ) : ∃ C d : ℝ, 1 ≤ C ∧ 2 ≤ d ∧
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s B : ℝ), s₀ ≤ s → IsScale X s B →
        ∀ u y : ℝ, (X.law.prod X.law).real {ω | ¬ Limits (speed₀ X) u (k*(s / X.α)) y
          (d*k*B^2) (C*k*(X.d⁻¹*B)) (film X ω)} ≤ Real.exp (-A*k) := by
  obtain ⟨rate,c,R,s₀,hl,hc,hR,hs₀,hE⟩ := uniform_errors h
  obtain ⟨K,hK,hb⟩ := record_bound hc hR A
  obtain ⟨C,d,H⟩ := choose_charge hl hc hK
  refine ⟨C,d,H.scale,H.wide,s₀,hs₀,?_⟩
  filter_upwards [eventually_ge_atTop 1,start_union H.wide A] with k hk hu
  intro S _ X s B hs hB u y
  have := X.prob
  have := film_prob X
  have hpres := FreeScores.film_preserving X
  have hB₀ : 0 < B := zero_lt_one.trans_le hB.1
  have hw : 1 ≤ (flat B).W (s / X.α) := one_le_pow₀ hB.1
  have hs' : 0 < s / X.α := div_pos (zero_lt_one.trans_le (hs₀.trans hs)) X.pos
  have hd := X.d_pos
  obtain ⟨E⟩ := hE S X s B hs hB u ⌊y⌋
  refine le_trans ?_ (hu (RecordBad E.Z K k) (hb (film_clocks X) hs' E k))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have hle (T : Set AxisZ) : (X.law.prod X.law) (film X ⁻¹' T) ≤ filmLaw X T :=
    Measure.le_map_apply hpres.measurable.aemeasurable _
  refine le_trans (measure_mono_ae ?_) (hle _)
  filter_upwards [FreeScores.film_regular X] with ω hω hbad
  change ¬ Limits _ _ _ _ _ _ (film X ω) at hbad
  by_contra hgood
  have h := film_cut hω.1
  have hf (p : History) (hp : Segment u (k*(s / X.α)) y (3*(d*k*B^2)) (film X ω) p) :
      p.centered (speed₀ X) ≤ C*k*(X.d⁻¹*B) ∧
      (d*k*B^2 ≤ |(p.displacement:ℝ)| →
        p.centered (speed₀ X) ≤ -4*(C*k*(X.d⁻¹*B))) := by
    have hx := hp.2.2.2 p.first ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
    rw [← Diameter.splice_start h hp.1] at hx
    have hi := start_idx (S := flat B) (s := s / X.α) hw H.wide hx
    have hg : film X ω ∉ RecordBad E.Z K k (idx (flat B) (s / X.α) ⌊y⌋ p.start) :=
      fun hm => hgood (mem_iUnion₂.mpr ⟨_,hi,hm⟩)
    obtain ⟨e,hn,hz,ha⟩ := panel_total E hc hs' hw hk hω.1 hω.2 h hp hg
    refine charge_bounds hl hc H (mul_pos (inv_pos.2 hd) hB₀) (zero_lt_one.trans_le hw)
      (Nat.cast_nonneg k) hn hz ?_
    have e1 : rate * (p.centered (speed₀ X) / (X.d⁻¹*B)) =
        rate * X.d * (p.centered (speed₀ X) / (flat B).B (s / X.α)) := by
      change _ = rate * X.d * (p.centered (speed₀ X) / B)
      field_simp
    rw [e1]
    exact ha
  exact hbad ⟨fun p hp => (hf p hp).1,fun p hp => (hf p hp).2⟩

/-- A score of at least C A in the width A² and a time at most r has a small probability. -/
theorem uniform_start (h : UniformFreeScores.{v}) {ε : ℝ} (he : 0 < ε) :
    ∃ C s₀ : ℝ, 0 < C ∧ 1 ≤ s₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), s₀ ≤ r → IsScale X r A →
        ∀ b u y : ℝ, b ≤ r / X.α → ∀ E,
          Reads (Reaches (speed₀ X) u b (A^2) (C*(X.d⁻¹*A)) y) E → (filmLaw X).real E ≤ ε := by
  obtain ⟨rate,c,F,s₀,hrate,hc,hF,hs₀,h⟩ := uniform_moment h
  let J := Diameter.grid (3*2*(1:ℕ)+2)
  let N : ℝ := J.card
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨C,hC,hCe⟩ : ∃ C : ℝ, 0 < C ∧ N*(N*(F*Real.exp (-(rate*C)))) ≤ ε := by
    refine ⟨max 1 (Real.log ((N*N*F+1)/ε)/rate),lt_max_of_lt_left zero_lt_one,?_⟩
    have h1 : Real.log ((N*N*F+1)/ε) ≤ rate*max 1 (Real.log ((N*N*F+1)/ε)/rate) := by
      rw [← div_le_iff₀' hrate]
      exact le_max_right _ _
    have h2 := (Real.log_le_iff_le_exp (by positivity)).1 h1
    rw [Real.exp_neg,← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ he] at h2
    linarith
  refine ⟨C,s₀,hC,hs₀,fun S _ X r A hr hA b u y hb E hE => ?_⟩
  have := X.prob
  have := film_prob X
  have hpres := FreeScores.film_preserving X
  have hA₀ : 0 < A := zero_lt_one.trans_le hA.1
  have hd := X.d_pos
  have hw : 1 ≤ (flat A).W (r / X.α) := one_le_pow₀ hA.1
  choose Z hZ using fun (i j : ℤ) => h S X r A hr hA u ⌊y⌋ i j
  let T (i j : ℤ) : Set AxisZ := {Y | Real.exp (rate*C) ≤ Z i j Y}
  have hT (i j : ℤ) : (filmLaw X).real (T i j) ≤ F*Real.exp (-(rate*C)) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := filmLaw X)
      (.of_forall (hZ i j).2.2.1) (hZ i j).2.2.2.2.1 (Real.exp (rate*C))
    have h2 : F * Real.exp (-c * |(i:ℝ)-j|) ≤ F := by
      refine mul_le_of_le_one_right hF.le (Real.exp_le_one_iff.2 ?_)
      rw [neg_mul]
      exact neg_nonpos.2 (by positivity)
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀' (Real.exp_pos _)]
    exact h1.trans ((hZ i j).2.2.2.2.2.trans h2)
  have hsub : film X ⁻¹' E ≤ᵐ[X.law.prod X.law]
      film X ⁻¹' (⋃ i ∈ J, ⋃ j ∈ J, T i j) := by
    filter_upwards [FreeScores.film_regular X] with ω hω hm
    obtain ⟨p,hp,h1,h2,h3,h4⟩ := (hE.2 _ hω.1).1 hm
    have hcut := film_cut hω.1
    have near {x : ℤ} (hx : x ∈ siteWindow y (A^2)) :
        x ∈ siteWindow y (3*(2*(1:ℕ)*(flat A).W (r / X.α))) := by
      refine (show |(x:ℝ)-y| ≤ A^2 from hx).trans ?_
      change A^2 ≤ 3*(2*((1:ℕ):ℝ)*A^2)
      rw [Nat.cast_one]
      nlinarith [sq_nonneg A]
    have hi := h3 p.first ⟨hp.1,le_rfl,hp.2.2.1⟩
    rw [← Diameter.splice_start hcut hp] at hi
    have hj : p.finish ∈ siteWindow y (A^2) := h3 p.last ⟨hp.2.1,hp.2.2.1,le_rfl⟩
    refine mem_iUnion₂.2 ⟨_,start_idx hw le_rfl (near hi),
      mem_iUnion₂.2 ⟨_,start_idx hw le_rfl (near hj),?_⟩⟩
    have hbest := ((hZ (idx (flat A) (r / X.α) ⌊y⌋ p.start)
      (idx (flat A) (r / X.α) ⌊y⌋ p.finish)).2.2.2.1 _ hω.1 hω.2).2 (.inr ⟨p,⟨hp,h1,
        h2.trans (Prod.Lex.toLex_mono ⟨by linarith,le_rfl⟩),idx_mem hw _ _,idx_mem hw _ _⟩,rfl⟩)
    refine le_trans (Real.exp_le_exp.2 ?_) hbest
    change rate*C ≤ rate*X.d*(p.centered (speed₀ X) / A)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hrate.le
    rw [← mul_div_assoc,le_div_iff₀ hA₀]
    calc C*A = X.d*(C*(X.d⁻¹*A)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hd.le
  have hm : (filmLaw X).real E ≤ (filmLaw X).real (⋃ i ∈ J, ⋃ j ∈ J, T i j) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [← hpres.measure_preimage hE.1.nullMeasurableSet]
    exact (measure_mono_ae hsub).trans
      (Measure.le_map_apply hpres.measurable.aemeasurable _)
  refine hm.trans (le_trans ?_ hCe)
  refine (measureReal_biUnion_finset_le J _).trans ?_
  refine (Finset.sum_le_card_nsmul J _ (N*(F*Real.exp (-(rate*C)))) fun i _ => ?_).trans_eq
    (nsmul_eq_mul _ _)
  refine (measureReal_biUnion_finset_le J _).trans ?_
  exact (Finset.sum_le_card_nsmul J _ _ fun j _ => hT i j).trans_eq (nsmul_eq_mul _ _)

end TetrominoDeposition.Mix.SharedLaunch
