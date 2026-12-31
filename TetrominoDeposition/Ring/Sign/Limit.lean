/-
Le Chen. At a fixed time the columns of a growing ring converge in mean to those of the line.
For T:ring-sign: Book, Chapter 13. The second moments on the ring are bounded uniformly in its
size by the depth of the search.
-/
module

public import TetrominoDeposition.Ring.Sign.Local
public import TetrominoDeposition.Ring.SignTarget
public import TetrominoDeposition.Ring.SearchClosure
public import TetrominoDeposition.Cell.FlatScore
public import TetrominoDeposition.Cell.PositiveSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Sign

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Variables that settle at Y after finitely many steps and have bounded second moments
converge to Y in mean. -/
lemma l1_settle {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ}
    (mX : ∀ n, AEStronglyMeasurable (X n) P) (h0 : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω)
    (hi : ∀ n, Integrable (fun ω => X n ω ^ 2) P) (hC : ∀ n, ∫ ω, X n ω ^ 2 ∂P ≤ C)
    (hY : Integrable Y P) (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y ω) :
    Tendsto (fun n => ∫ ω, |X n ω - Y ω| ∂P) atTop (𝓝 0) := by
  have iX (n : ℕ) : Integrable (X n) P :=
    ((memLp_two_iff_integrable_sq (mX n)).mpr (hi n)).integrable one_le_two
  have C0 : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg (X 0 ω)).trans (hC 0)
  -- the tail of Y
  have hT : Tendsto (fun k : ℕ => ∫ ω, max (Y ω - k) 0 ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun (k : ℕ) ω => max (Y ω - k) 0) (f := fun _ => (0:ℝ)) (fun ω => |Y ω|)
      (fun k => (hY.sub (integrable_const _)).pos_part.aestronglyMeasurable) hY.abs
      (fun k => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((sub_le_self _ (Nat.cast_nonneg k)).trans (le_abs_self _)) (abs_nonneg _))
      (Eventually.of_forall fun ω => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈Y ω⌉₊] with k hk
        exact (max_eq_right (sub_nonpos.mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)))).symm)
    simpa using this
  -- the part below a level
  have hB (k : ℕ) : Tendsto (fun n => ∫ ω, |min (X n ω) k - min (Y ω) k| ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => |min (X n ω) k - min (Y ω) k|) (f := fun _ => (0:ℝ)) (fun _ => (k:ℝ))
      (fun n => (((iX n).inf (integrable_const _)).sub
        (hY.inf (integrable_const _))).abs.aestronglyMeasurable) (integrable_const _)
      (fun n => by
        filter_upwards [h0 n, hY0] with ω h₁ h₂
        have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor
        · linarith [le_min h₁ k0, min_le_right (Y ω) (k:ℝ)]
        · linarith [le_min h₂ k0, min_le_right (X n ω) (k:ℝ)])
      (by
        filter_upwards [he] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω] with n hn
        rw [hn, sub_self, abs_zero])
    simpa using this
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨k, hk₁, hk₂, hk₃⟩ : ∃ k : ℕ, 0 < k ∧ C / k < ε / 3 ∧ ∫ ω, max (Y ω - k) 0 ∂P < ε / 3 := by
    have h₁ := (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds (show 0 < ε/3 by positivity))
    have h₂ := hT.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))
    obtain ⟨k, h⟩ := ((eventually_gt_atTop 0).and (h₁.and h₂)).exists
    exact ⟨k, h.1, h.2.1, h.2.2⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((hB k).eventually (gt_mem_nhds (show 0 < ε/3 by positivity)))
  refine ⟨n₀, fun n hn => ?_⟩
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk₁
  have i₁ : Integrable (fun ω => |min (X n ω) k - min (Y ω) k|) P :=
    (((iX n).inf (integrable_const _)).sub (hY.inf (integrable_const _))).abs
  have i₂ : Integrable (fun ω => X n ω ^ 2 / k) P := (hi n).div_const _
  have i₃ : Integrable (fun ω => max (Y ω - k) 0) P := (hY.sub (integrable_const _)).pos_part
  have bound : ∫ ω, |X n ω - Y ω| ∂P ≤
      ∫ ω, |min (X n ω) k - min (Y ω) k| ∂P + ∫ ω, X n ω ^ 2 / k ∂P + ∫ ω, max (Y ω - k) 0 ∂P := by
    have i₁₂ : Integrable (fun ω => |min (X n ω) k - min (Y ω) k| + X n ω ^ 2 / k) P := i₁.add i₂
    rw [← integral_add i₁ i₂, ← integral_add i₁₂ i₃]
    refine integral_mono_ae ((iX n).sub hY).abs (i₁₂.add i₃) ?_
    filter_upwards [h0 n] with ω hx
    have a₁ : X n ω - min (X n ω) k ≤ X n ω ^ 2 / k := by
      rw [le_div_iff₀ kp]
      rcases le_total (X n ω) k with h | h
      · rw [min_eq_left h, sub_self, zero_mul]; positivity
      · rw [min_eq_right h]; nlinarith
    have a₂ : Y ω - min (Y ω) k = max (Y ω - k) 0 := by
      rcases le_total (Y ω) k with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    have b₁ : 0 ≤ X n ω - min (X n ω) k := sub_nonneg.mpr (min_le_left _ _)
    have b₂ : 0 ≤ Y ω - min (Y ω) k := sub_nonneg.mpr (min_le_left _ _)
    rw [← a₂, abs_le]
    have := le_abs_self (min (X n ω) k - min (Y ω) k)
    have := neg_abs_le (min (X n ω) k - min (Y ω) k)
    constructor <;> linarith
  have h₂ : ∫ ω, X n ω ^ 2 / k ∂P ≤ C / k := by
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hC n) kp.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith [hn₀ n hn]

variable {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma large_admissible (j : ℕ) : Admissible (j+5) μ := by
  have hb : ∀ g : Mark, Landing.width g ≤ 4 := by decide
  exact ⟨by omega, fun g _ => by have := hb g; omega⟩

/-- Height at the clock time, as a function of the letters. -/
lemma own_time {M : ℕ} [NeZero M] (ha : Admissible M μ) (h : Inputs μ P N B) (t : Time)
    (F : Surface M → ℝ) (hF : ∀ w, Fits w → |F (run w 0)| ≤ 4 * (w.length : ℝ)) :
    Integrable (fun ω => F (own M (N ω) (B ω) t)) P ∧
      Integrable (fun n : ℕ => ∫ z, F (height z n) ∂streamLaw M μ) (poissonMeasure (M * t)) ∧
      ∫ ω, F (own M (N ω) (B ω) t) ∂P =
        ∫ n : ℕ, (∫ z, F (height z n) ∂streamLaw M μ) ∂poissonMeasure (M * t) := by
  obtain ⟨mk, hx, hi⟩ := own_law M h
  exact time_mean ha hx mk.eval (total_law M h.1 t)
    (hi.comp (measurable_pi_apply t) measurable_id) (fun w => F (run w 0)) hF

lemma own_fits {M : ℕ} [NeZero M] (ha : Admissible M μ) (h : Inputs μ P N B) (t : Time) :
    ∀ᵐ ω ∂P, Fits (past (ownLetter M (N ω) (B ω)) (total (sites M (N ω)) t)) := by
  filter_upwards [(own_law M h).2.1.fits_ae ha] with ω hω using hω _

/-- The second moment does not depend on the size of the ring. -/
lemma own_square {M : ℕ} [NeZero M] (ha : Admissible M μ) (h : Inputs μ P N B) (t : Time)
    (x : ZMod M) :
    Integrable (fun ω => own M (N ω) (B ω) t x ^ 2) P ∧
      ∫ ω, own M (N ω) (B ω) t x ^ 2 ∂P ≤ 32 * Real.exp (Real.exp 1 * (24 * (t:ℝ))) := by
  obtain ⟨hx, hi⟩ := uniform_anchors M h
  have mk := (total_meas M).comp ((sites_meas M).comp h.1.1)
  let K : Ω → ℕ := fun ω => total (sites M (N ω)) t
  let X : Ω → ℕ → ZMod M := fun ω => anchor (sites M (N ω))
  have hd := time_depth hx (fun _ => 0) K measurable_const mk.eval
    (hi.comp (φ := fun f : Time → ℕ => ((0:ℕ), f t))
      (measurable_const.prodMk (measurable_pi_apply t)) measurable_id) t (total_law M h.1 t)
    .output x
  obtain ⟨i₁, b₁⟩ := hd.2.2.2.2 1
  have ia := (own_time ha h t (fun p => p x) fun w hw => by
    have := run_bounds ha.1 hw x
    rw [abs_of_nonneg this.1]
    exact this.2).1
  have hb : ∀ᵐ ω ∂P, own M (N ω) (B ω) t x ^ 2 ≤
      32 * Real.exp (1 * (Cell.extent (seek .output (slice (X ω) 0 (K ω)) x) : ℝ)) := by
    filter_upwards [own_fits ha h t] with ω hw
    have s := ((ringSearch.{0} M).2.1.2.2 (past (ownLetter M (N ω) (B ω)) (K ω))).2 hw x
    have e : (past (ownLetter M (N ω) (B ω)) (K ω)).map Prod.fst = slice (X ω) 0 (K ω) := by
      simp only [past, slice, List.map_map, zero_add]
      rfl
    have s₁ := s.1
    simp only [e] at s₁
    have s₀ := (run_bounds ha.1 hw x).1
    let d : ℝ := (depth .output (slice (X ω) 0 (K ω)) x : ℝ)
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ d from Nat.cast_nonneg _)
    have d0 : 0 ≤ d := Nat.cast_nonneg _
    change (run (past (ownLetter M (N ω) (B ω)) (K ω)) 0 x) ^ 2 ≤ 32 * Real.exp (1 * d)
    rw [one_mul]
    change run (past (ownLetter M (N ω) (B ω)) (K ω)) 0 x ≤ 4 * d at s₁
    have : (run (past (ownLetter M (N ω) (B ω)) (K ω)) 0 x) ^ 2 ≤ (4*d)^2 :=
      pow_le_pow_left₀ s₀ s₁ 2
    nlinarith
  have i₂ : Integrable (fun ω => own M (N ω) (B ω) t x ^ 2) P :=
    (i₁.const_mul 32).mono' (ia.aestronglyMeasurable.pow 2) (hb.mono fun ω hω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hω)
  refine ⟨i₂, (integral_mono_ae i₂ (i₁.const_mul 32) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left b₁ (by norm_num)

omit [IsProbabilityMeasure μ] in
/-- The flat height on the line is the score of the best path from zero. -/
theorem line_score (h : Inputs μ P N B) {H : Ω → Time → Profile ℕ} (hH : FlatLine P N B H) :
    ∀ᵐ ω ∂P, ∀ (z : ℤ) (t : Time), (H ω t z : ℝ) = Cell.scoreFromZero N B .output 0 z t ω := by
  obtain ⟨-, -, -, U, _V, -, -, hU⟩ := graphicalConstruction.{0}
  filter_upwards [hH, Cell.search_event h.1] with ω hω hw z t
  obtain ⟨he, hp, -⟩ := hU (N ω) hw.1 (B ω)
  rw [(he.1 0 0).2 _ hω]
  have e : (U (N ω) (B ω) 0 0 t z : ℝ) = flow Cell.realStep (N ω) (B ω) 0 (fun _ => 0) t z := by
    have hi := (hp 0 t bot_le z).2.1 (0 : Profile ℕ)
    have hr := Cell.profile_max (b := B ω) (s := 0) (t := t) (y := z) hw.1 (fun _ => 0)
    apply le_antisymm
    · obtain ⟨p, hp, he⟩ := hi.1
      have h := hr.2 (mem_image_of_mem (Cell.offer (fun _ => 0)) hp)
      simp only [Pi.zero_apply, Nat.cast_zero, zero_add] at he
      simpa only [Cell.offer, zero_add, he, Int.cast_natCast] using h
    · obtain ⟨p, hp, he⟩ := hr.1
      have h := hi.2 (mem_image_of_mem
        (fun p : List ℤ × ℤ × ℤ => ((0:Profile ℕ) p.2.1 : ℤ) + p.2.2) hp)
      simp only [Pi.zero_apply, Nat.cast_zero, zero_add] at h
      rw [← he]
      simp only [Cell.offer, zero_add]
      exact_mod_cast h
  rw [e]
  simpa only [zero_mul, sub_zero, Cell.scoreFromZero] using Cell.affine_height hw.1 (B ω) t z 0

omit [IsProbabilityMeasure μ] in
lemma line_int (h : Inputs μ P N B) {H : Ω → Time → Profile ℕ} (hH : FlatLine P N B H) (t : Time)
    (z : ℤ) : Integrable (fun ω => (H ω t z : ℝ)) P :=
  (Cell.fromZero_int h .output 0 z t).congr
    ((line_score h hH).mono fun _ hω => (hω z t).symm)

/-- The heights on the ring of j+5 sites, with its clocks centred at the origin. -/
def nearby (N : Ω → Counts) (B : Ω → Marks) (j : ℕ) (ω : Ω) (t : Time) : Surface (j+5) :=
  own (j+5) (counters (j+5) (N ω)) (relabel (j+5) (B ω)) t

/-- **The ring tends to the line** in mean, at a fixed time and site. -/
theorem ring_to_line (h : Inputs μ P N B) {H : Ω → Time → Profile ℕ} (hH : FlatLine P N B H)
    (t : Time) (x : ℤ) :
    Tendsto (fun j : ℕ => ∫ ω, |nearby N B j ω t x - H ω t x| ∂P) atTop (𝓝 0) := by
  have hc (j : ℕ) := relabel_inputs (j+5) h
  have ha (j : ℕ) : Admissible (j+5) μ := large_admissible j
  refine l1_settle (X := fun j ω => nearby N B j ω t x) (Y := fun ω => (H ω t x : ℝ))
    (fun j => ?_) (fun j => ?_) (fun j => (own_square (ha j) (hc j) t x).1)
    (fun j => (own_square (ha j) (hc j) t x).2) (line_int h hH t x)
    (Eventually.of_forall fun _ => Nat.cast_nonneg _) ?_
  · exact (own_time (ha j) (hc j) t (fun p => p x) fun w hw => by
      have := run_bounds (ha j).1 hw x
      rw [abs_of_nonneg this.1]
      exact this.2).1.aestronglyMeasurable
  · filter_upwards [own_fits (ha j) (hc j) t] with ω hw
    exact (run_bounds (ha j).1 hw x).1
  · filter_upwards [hH, Cell.search_event h.1] with ω hω hg
    obtain ⟨k, hk⟩ := hg.1.2 0 t bot_le x
    filter_upwards [eventually_ge_atTop (2*(x.natAbs + 4*(k+1)))] with j hj
    exact own_local (by omega) (counters_regular hg.1.1 _) hω
      (relabel_close (N ω) (B ω) x (k+1) (j+5) (by omega)) hk

end TetrominoDeposition.Ring.Sign
