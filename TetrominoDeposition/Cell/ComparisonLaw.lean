/-
Le Chen. Probabilities for the spatial comparison: scores over any window, the depth of a
search, and the speed as a function of the fraction alone. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LocalCoverTarget
public import TetrominoDeposition.Cell.ConcentrationClosure
public import TetrominoDeposition.Cell.DeficitClosure
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.IncomingTilt
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

universe v

namespace SpatialTest

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {n : Counts} {s t : Time} {u : ℝ} {z : ℤ}

/-- The run from a line, with the line removed, is the score of the window. -/
lemma run_score (hn : good n) (m : Marks) (hst : s ≤ t) (z : ℤ) (u : ℝ) :
    flow realStep n m s (initialLine u) t z - u*z =
      lineScore n m z ⟨(s,t),hst⟩ .output u := by
  rw [lineScore, incoming_eq]
  exact (tilted_incoming (s:=s) (t:=t) (b:=m) (y:=z) hn hst u).csSup_eq.symm

/-- The law of a score depends only on the duration. -/
lemma window_law (h : MarkedClocks α P N B) (hst : s ≤ t) (z : ℤ) (u : ℝ) :
    IdentDistrib (fun ω => lineScore (N ω) (marks (B ω)) z ⟨(s,t),hst⟩ .output u)
      (scoreFromZero N (marks ∘ B) .output u 0 (t-s)) P P := by
  have hi := cell_inputs h
  have e := (field_split hi s).2.comp (observe_meas .output u (t-s) z).fst
  have hw : moveWindow s (initialWindow (t-s)) = ⟨(s,t),hst⟩ := by
    apply Subtype.ext
    simp only [moveWindow, initialWindow, add_zero, add_tsub_cancel_of_le hst]
  have e' : IdentDistrib (fun ω => lineScore (N ω) (marks (B ω)) z ⟨(s,t),hst⟩ .output u)
      (scoreFromZero N (marks ∘ B) .output u z (t-s)) P P := by
    have hf : (fun ω => lineScore (N ω) (marks (B ω)) z ⟨(s,t),hst⟩ .output u) =
        (fun X => (observe .output u (t-s) z X).1) ∘ laterScores s ∘ sampleScores N (marks ∘ B) := by
      funext ω
      change _ = lineScore (N ω) (marks (B ω)) z (moveWindow s (initialWindow (t-s))) .output u
      rw [hw]
    rw [hf]
    exact e
  exact e'.trans (same_score hi .output u (t-s) z)

/-- Deviations about the common mean, on any window and at any site. -/
lemma window_tail (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (hst : s ≤ t) (z : ℤ)
    (hu : |u| ≤ 1/2) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |lineScore (N ω) (marks (B ω)) z ⟨(s,t),hst⟩ .output u -
      ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 (t-s) ω ∂P|} ≤
      2 * Real.exp (-(min (r^2 / (1 + ((t-s : Time):ℝ))) r) / (4 * (gainBound α (1/2))^2)) := by
  have hc := (scoreConcentration α hα (1/2) (by norm_num) Ω P N B h u hu 0 (t-s)).2 r hr
  refine le_of_eq_of_le ?_ hc
  let c := ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 (t-s) ω ∂P
  have mc : Measurable fun x : ℝ => |x - c| := (continuous_id.sub continuous_const).abs.measurable
  have e := (window_law h hst z u).comp mc
  have hm : MeasurableSet {x : ℝ | r ≤ x} := measurableSet_Ici
  exact congrArg ENNReal.toReal (e.measure_mem_eq hm)

/-- The probability of a search deeper than 73 T in a window of length at most T. -/
lemma depth_tail (h : MarkedClocks α P N B) (hst : s ≤ t) (x : ℤ) {T : ℝ} {k : ℕ}
    (hT : ((t:ℝ) - s) ≤ T) (hT₀ : 0 < T) (hk : 73*T ≤ k) :
    P.real {ω | chain (N ω) s k x (Ioc s t)} ≤ Real.exp (-T) := by
  have hk1 : 1 ≤ k := by
    have : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast this
  have h₀ : (0:ℝ) ≤ (t:ℝ) - s := sub_nonneg.2 (by exact_mod_cast hst)
  refine ((depth_and_good h.1).1 s t hst x k hk1).2.trans ?_
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have e₁ := Real.pow_div_factorial_le_exp (24*((t:ℝ)-s)*Real.exp 1) (by positivity) k
  have e₂ : (24*((t:ℝ)-s))^k / k.factorial =
      (24*((t:ℝ)-s)*Real.exp 1)^k / k.factorial * Real.exp (-(k:ℝ)) := by
    have e₃ : Real.exp 1 ^ k * Real.exp (-(k:ℝ)) = 1 := by
      rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_pow (24*((t:ℝ)-s)) (Real.exp 1), div_mul_eq_mul_div, mul_assoc, e₃, mul_one]
  rw [e₂]
  refine (mul_le_mul_of_nonneg_right e₁ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have : 24*((t:ℝ)-s)*Real.exp 1 ≤ 72*T := by
    calc 24*((t:ℝ)-s)*Real.exp 1 ≤ 24*T*3 := by gcongr
      _ = 72*T := by ring
  linarith

/-- The speed depends only on the fraction. -/
lemma velocity_same {Ω' : Type v} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {M : Ω' → Counts} {A : Ω' → Bits} (h : MarkedClocks α P N B) (g : MarkedClocks α Q M A) :
    velocity P N (marks ∘ B) = velocity Q M (marks ∘ A) := by
  have hl : IdentDistrib (fun ω => (N ω,marks (B ω))) (fun ω => (M ω,marks (A ω))) P Q :=
    (input_law h g).comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))
  have mean : ∀ (u : ℝ) (T : Time), ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 T ω ∂P =
      ∫ ω, scoreFromZero M (marks ∘ A) .output u 0 T ω ∂Q := by
    intro u T
    have e := (hl.comp scores_meas).comp (observe_meas .output u T 0).fst
    have e₁ : (fun ω => scoreFromZero N (marks ∘ B) .output u 0 T ω) =ᵐ[P]
        fun ω => (observe .output u T 0 (readScores (N ω,marks (B ω)))).1 := by
      filter_upwards [search_event h.1] with ω hω
      rw [scores_eq hω.1 hω.2]; rfl
    have e₂ : (fun ω => scoreFromZero M (marks ∘ A) .output u 0 T ω) =ᵐ[Q]
        fun ω => (observe .output u T 0 (readScores (M ω,marks (A ω)))).1 := by
      filter_upwards [search_event g.1] with ω hω
      rw [scores_eq hω.1 hω.2]; rfl
    rw [integral_congr_ae e₁, integral_congr_ae e₂]
    exact e.integral_eq
  funext u
  unfold velocity lineSpeed
  simp only [mean]

/-- The speed at a fraction, chosen before any realization. -/
lemma speed_exists (α : unitInterval) : ∃ V : ℝ → ℝ, ∀ (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B → velocity P N (marks ∘ B) = V := by
  obtain ⟨S,_,Q,_,M,A,g⟩ := bits_exist.{v} α
  exact ⟨velocity Q M (marks ∘ A),fun Ω _ P _ N B h => velocity_same h g⟩

end SpatialTest

end TetrominoDeposition.Cell
