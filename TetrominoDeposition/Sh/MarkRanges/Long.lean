/-
Le Chen. P:sh-chord A3, Chapter 20. Combine A2 many-terminal tests at long times with the
single-site estimate. The latter uses the larger absolute tilt bound |o|+a. Adapted from
Cell/LongWindow, LongStrip and RangeStrips.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Short
public import TetrominoDeposition.Sh.MarkRanges.Ratio
public import TetrominoDeposition.Sh.SlopesProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkRanges

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}
  {o κ J W η ρ z₀ : ℝ}

def LongTests (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (H : TailParameters)
    (v : ℝ → ℝ) (o a T q : ℝ) :=
  ∀ t l : Time, ∀ w e : ℝ, |w| < a → tp T (-3) ≤ edgeDist a w →
    tp T 960 ≤ (l:ℝ) → (l:ℝ) ≤ 2*T → tp T 480 ≤ e → e ≤ tp T 510 →
    ∀ X : ℝ, P.real (highStrip N M v t l (o+w) (width (centred v o) a l w e) e X) ≤
      (10000000*(envelope H (centred v o) a w l e/e))^q + T^(-5*q)

structure Estimates (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (H : TailParameters)
    (v : ℝ → ℝ) (o a T q : ℝ) : Prop where
  many : LongTests P N M H v o a T q
  site : ∃ C : ℝ, C ≤ tp T 1 ∧ 0 < C ∧ SiteEstimate P N M (|o|+a) C q

lemma epochs [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hμ : 0 < chordClock μ) (ha : 0 < a) (hc' : 0 < c) (hq : 8 ≤ q)
    (hκ : κ < chordClock μ) (hm : Margin (centred (velocity P N M) o) a κ c) :
    ∀ᶠ T : ℝ in atTop, ∀ H : TailParameters,
      H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H → H.K ∈ markUsable P N M o H a q →
      LongTests P N M H (velocity P N M) o a T q := by
  have many := (markPrescribedAndMany slopeInterval Speed.comparison).2 μ hμ Ω P N M hc
    o a κ c q ha hc' hq hκ hm
  filter_upwards [many] with T hT
  intro H hH hr hp hk t l w e hw hρ hl hl' he he' X
  simp only [tp,show (960:ℝ)/1000 = 96/100 by norm_num,
    show (480:ℝ)/1000 = 48/100 by norm_num,show (510:ℝ)/1000 = 51/100 by norm_num] at hl he he'
  exact (hT H hH hr hp hk t l w e hw hρ hl hl' he he' X).2

lemma long_strip_jar (hf : WindowData H (centred v o) a b T R A r q L D h)
    (hw : rangeSlope (centred v o) a b L h R w) (hl : tp T 960 ≤ (l:ℝ)) (hu : (l:ℝ) ≤ L)
    (he : e = pieceTolerance L (A*h) l) (hp : 1 ≤ p) (he' : p*e ≤ tp T 510)
    (hm : LongTests P N M H v o a T q) (t : Time) (X : ℝ) :
    P.real (highStrip N M v t l (o+w) (R^8*D) (p*e) X)*p^2 ≤
      stripBudget R r q*((l:ℝ)/L)^2 := by
  have ho := hf.ord
  have hv := hf.convex
  have hx := (one_le_tp hf.time (by norm_num : (0:ℝ) ≤ 960)).trans hl
  have hx' := zero_lt_one.trans_le hx
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le ho.big
  have h₀ : tp T 480 ≤ e := by
    rw [he]
    exact long_tolerance hf.time hl hu (hf.length.trans hf.ceiling) hf.height ho.big
  have he₀ := (tp_pos hf.time _).trans_le h₀
  have he₁ : e ≤ A*h := he.symm ▸ tolerance_le (mul_pos hA hh) hx' hu
  obtain ⟨η,hη,hη',hw₁,hw₂⟩ := width_fraction_jar ho hv hw hh hf.widthLo hx' hu
    (hf.minSite.trans h₀) he₁
  have he₂ := le_mul_of_one_le_left he₀.le hp
  have hD := (one_le_div ((abs_nonneg w).trans_lt hw.1)).mpr (hf.minSite.trans h₀)
  have h₁ := strip_envelope ho hf.slope hw hη hx' hu
    (hD.trans (Slope.width_lower hv hw.1 hx' he₀)) hf.widthLo hw₂
  have h₂ := strip_ratio_jar hv ho hw.1 hx hu hη hp hh hf.level he hf.equation h₁
  have h₃ := (Slope.envelope_controlled ho.valid hv hw.1 hx).lower _ (he₀.trans_le he₂)
  have h₄ := long_strip_tail ho hf.time hp hf.level hη hη' (div_pos hx' (hx'.trans_le hu))
    ((div_le_one (hx'.trans_le hu)).mpr hu) he₀ he' h₃ h₂
  have h₅ := hw₁.trans (Slope.width_mono hv hw.1 hx' he₀ le_rfl he₂)
  have hw₀ := zero_lt_one.trans_le hf.widthLo
  have hr := zero_lt_one.trans_le ho.period
  have hr' := zero_lt_one.trans_le hf.level
  have hd := zero_lt_one.trans_le hf.bigD
  refine le_trans (tile_strip_jar (by positivity) ((mul_pos hη hw₀).trans_le h₅)
    (by positivity : 0 ≤ 2*(R^(-(12032:ℝ))*r^(-q)*η*((l:ℝ)/L)^2)) X ?_)
    (strip_total hη hη' ho.ratio hr' hw₀ hf.width h₅ q _)
  intro Y
  exact (mul_le_mul_of_nonneg_right
    (hm t l w _ hw.1 (hf.edge hw) hl (hu.trans hf.length) (h₀.trans he₂) he' Y)
    (sq_nonneg p)).trans h₄

lemma range_strips_jar [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hf : WindowData H (centred (velocity P N M) o) a b T R A r q L D h)
    (ha : Estimates P N M H (velocity P N M) o a T q)
    (hw : rangeSlope (centred (velocity P N M) o) a b L h R w)
    (hl : 1 ≤ (l:ℝ)) (hu : (l:ℝ) ≤ L) :
    let v := velocity P N M
    let e := pieceTolerance L (A*h) l
    stripEstimate P N M v l (o+w) (R^8*D) e (stripBudget R r q*((l:ℝ)/L)^2) := by
  intro v e t X p hp
  have ho := hf.ord
  obtain ⟨C,hC,hC',ht⟩ := ha.site
  by_cases hb : (l:ℝ) ≤ tp T 960 ∨ tp T 510 ≤ p*e
  · exact short_strip_jar hc hf.time (by linarith only [ho.moment]) hl hu
      (hf.length.trans hf.ceiling) hf.height ho.big hp hC hC' rfl
      ((abs_add_le o w).trans_lt (by linarith only [hw.1] : |o|+|w| < |o|+a)) ht hb
      hf.level hf.levelHi (zero_lt_one.trans_le ho.period) hf.period
      (mul_nonneg (by positivity) (zero_le_one.trans hf.bigD)) hf.strip t X
  obtain ⟨h₁,h₂⟩ := not_or.mp hb
  exact long_strip_jar hf hw (le_of_not_ge h₁) hu rfl hp (le_of_not_ge h₂) ha.many t X

end TetrominoDeposition.Sh.Link.MarkRanges
