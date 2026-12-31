/-
Le Chen. The chance that the flat height exceeds on a grid window of the slab,
through the rate. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnRate
public import TetrominoDeposition.Cell.ComparisonLaw
public import TetrominoDeposition.Cell.LineWord

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open DisjCert Rate

universe u

/-- Over an empty window the flat height is zero. -/
lemma flat_empty {n : Counts} (hn : good n) (M : Bits) (s : Time) (y : ℤ) :
    FlatScore n M s s y = 0 := by
  obtain ⟨Λ,he⟩ := (Competition.eventually_flow hn (le_refl s) y).exists
  obtain ⟨J,hJ,-⟩ := Competition.schedule_exists hn.1 s s Λ
  have hnil : J = [] := List.eq_nil_iff_forall_not_mem.2 fun k hk => by
    obtain ⟨-,h₁,h₂⟩ := (hJ.1 k).1 hk
    exact absurd h₂ (not_lt.2 h₁)
  unfold FlatScore
  rw [he M, ← hJ.flow_eq hn, hnil]
  simp [Competition.letters, initialLine]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {I : ℝ → ℝ}

/-- The law of the flat height over a window depends only on its duration. -/
lemma flat_law (h : MarkedClocks α P N B) {s t : Time} (hst : s ≤ t) (y : ℤ) (c : ℝ) :
    P {ω | c ≤ FlatScore (N ω) (B ω) s t y} =
      P {ω | c ≤ FlatScore (N ω) (B ω) 0 (t - s) 0} := by
  have e₁ : P {ω | c ≤ FlatScore (N ω) (B ω) s t y} =
      P {ω | c ≤ lineScore (N ω) (marks (B ω)) y ⟨(s,t),hst⟩ .output 0} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [search_event h.1] with ω hω
    have e := SpatialTest.run_score hω.1 (marks (B ω)) hst y 0
    rw [zero_mul, sub_zero] at e
    change c ≤ flow realStep (N ω) (marks (B ω)) s (initialLine 0) t y ↔ _
    rw [e]
  have e₂ : P {ω | c ≤ FlatScore (N ω) (B ω) 0 (t - s) 0} =
      P {ω | c ≤ scoreFromZero N (marks ∘ B) .output 0 0 (t - s) ω} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [search_event h.1] with ω hω
    have e := SpatialTest.run_score hω.1 (marks (B ω)) (zero_le : (0:Time) ≤ t - s) 0 0
    rw [zero_mul, sub_zero] at e
    change c ≤ flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (t - s) 0 ↔ _
    rw [e]; exact Iff.rfl
  rw [e₁, e₂]
  exact (SpatialTest.window_law h hst y 0).measure_mem_eq measurableSet_Ici

/-- The infimum form of the rate: a gain of β per unit time over j units has
chance at most exp(−j I(β)). -/
lemma gain_le (hI : RateBasics.{u} α I) (h : MarkedClocks α P N B) {β : ℝ} (hβ : 0 < β)
    {j : ℕ} (hj : 1 ≤ j) : gainProb P N B β j ≤ Real.exp (-(j * I β)) := by
  obtain ⟨hpos,hglb,-⟩ := hI.1 Ω P N B h β hβ
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have g : I β ≤ -(Real.log (gainProb P N B β j) / j) := hglb.1 ⟨j,hj,rfl⟩
  have g' : Real.log (gainProb P N B β j) ≤ -(j * I β) := by
    have := mul_le_mul_of_nonneg_left g hj'.le
    have e : (j:ℝ) * -(Real.log (gainProb P N B β j) / j) = -Real.log (gainProb P N B β j) := by
      field_simp
    linarith
  exact (Real.log_le_iff_le_exp (hpos j hj)).1 g'

/-- One flat-height event of the slab. Over the grid window from s₀ + a to
s₀ + b, inside a slab of L units, the chance that the flat height earns v times
the duration plus G is at most exp(−L I(G/L)). -/
theorem window_chance (hI : RateBasics.{u} α I) (h : MarkedClocks α P N B) (s₀ : Time)
    {a b L : ℕ} (hab : a ≤ b) (hbL : b ≤ L) {G : ℝ} (hG : 0 < G) (y : ℤ) :
    P {ω | velocity P N (marks ∘ B) 0 * ((b - a : ℕ) : ℝ) + G ≤
        FlatScore (N ω) (B ω) (s₀ + (a : Time)) (s₀ + (b : Time)) y} ≤
      ENNReal.ofReal (Real.exp (-(L * I (G/L)))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
    filter_upwards [search_event h.1] with ω hω hmem
    have hmem' : velocity P N (marks ∘ B) 0 * ((a - a : ℕ) : ℝ) + G ≤
      FlatScore (N ω) (B ω) (s₀ + (a : Time)) (s₀ + (a : Time)) y := hmem
    rw [flat_empty hω.1, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add] at hmem'
    exact absurd hmem' (not_le.2 hG)
  obtain ⟨j,hj⟩ : ∃ j, j = b - a := ⟨_,rfl⟩
  have hj1 : 1 ≤ j := by omega
  have hjL : j ≤ L := by omega
  have hj' : (0:ℝ) < j := by exact_mod_cast hj1
  have hjL' : (j:ℝ) ≤ L := by exact_mod_cast hjL
  have hL' : (0:ℝ) < L := hj'.trans_le hjL'
  have hst : s₀ + (a : Time) ≤ s₀ + (b : Time) := by gcongr
  have hdur : s₀ + (b : Time) - (s₀ + (a : Time)) = (j : Time) := by
    rw [add_tsub_add_eq_tsub_left, hj, Nat.cast_tsub]
  rw [flat_law h hst y, hdur, ← hj, ← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : velocity P N (marks ∘ B) 0 * (j:ℝ) + G = (velocity P N (marks ∘ B) 0 + G/j) * j := by
    field_simp
  rw [e]
  refine (gain_le hI h (div_pos hG hj') hj1).trans (Real.exp_le_exp.2 ?_)
  have r := rate_ray hI.2.2.2.1 hI.2.1 (div_pos hG hL') (div_le_div_of_nonneg_left hG.le hj' hjL')
  have r' : I (G/L) * L ≤ I (G/j) * j := by
    have := mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ j * L / G by positivity)
    calc I (G/L) * L = I (G/L) * (G/j) * (j * L / G) := by field_simp
      _ ≤ I (G/j) * (G/L) * (j * L / G) := this
      _ = I (G/j) * j := by field_simp
  linarith

end Return

end TetrominoDeposition.Cell
