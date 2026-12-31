/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Use spatial oscillation
on the grid to the right. Adapted from Cell.PhysicalExcess modules GridExchange, GridSignal
and GridProof.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

section

private lemma grid_algebra {h b e L x y j v q A F : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hl : L ≤ e / 4 * (h * b))
    (hq : -L ≤ (q - v) / b) (hx : 1 + e < (x - y) / b ^ 2)
    (hj : j - y ≤ e / 4 * b ^ 2)
    (ha : q + h * (x - y) ≤ A + h * (j - y) + F) :
    e / 2 ≤ max ((A - v) / (h * b ^ 2) - 1) 0 + F / (h * b ^ 2) := by
  apply le_trans _ (add_le_add (le_max_left _ _) le_rfl)
  rw [sub_add_eq_add_sub,le_sub_iff_add_le,← add_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hl' := mul_le_mul_of_nonneg_right hl hb.le
  have hq' := (le_div_iff₀ hb).mp hq
  have hx' := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp hx) hh
  have hj' := mul_le_mul_of_nonneg_left hj hh.le
  linarith only [hl',hq',hx',hj',ha]

variable {Ω : Type*} {N : Ω → Counts}

/-- A signed excess gives either a large positive part at the grid point to
the right or a large flat increment. -/
lemma grid_force {v₀ h b e L F : ℝ} {ω : Ω} {t : Time} {x y j q : ℤ}
    (hn : good (N ω)) (hb : 0 < b) (hh : 0 < h) (hl : L ≤ e / 4 * (h * b))
    (hw : q ∈ weightsAt (N ω) Upright.M 0 t x y)
    (hq : -L ≤ ((q : ℝ) - (t : ℝ) * v₀) / b)
    (hx : 1 + e < ((x : ℝ) - y) / b ^ 2)
    (hyj : y ≤ j) (hj : (j : ℝ) - y ≤ e / 4 * b ^ 2)
    (hf : scoreFromZero N (fun _ => Upright.M) .output 0 y t ω -
      scoreFromZero N (fun _ => Upright.M) .output 0 j t ω ≤ F) :
    e / 2 ≤ max (tilted N v₀ h b t j ω - 1) 0 + F / (h * b ^ 2) := by
  obtain ⟨cs,hw⟩ := hw
  apply grid_algebra hb hh hl hq hx hj
  exact (FixedTails.route_le (p := (cs,x,q)) hn hw h).trans
    ((grid_exchange hn Upright.M t hh hyj).trans (add_le_add le_rfl hf))

end

section

variable {Ω : Type*} {N : Ω → Counts}

def gridFlat (N : Ω → Counts) (t : Time) (ω : Ω) : Profile ℝ :=
  fun i => scoreFromZero N (fun _ => Upright.M) .output 0 i t ω

/-- Center each oscillation at the grid point itself, so only the mesh length
enters its radius. -/
def gridSignal (N : Ω → Counts) (v₀ h b e : ℝ) (t : Time) (j : ℤ)
    (ω : Ω) : ℝ :=
  max (tilted N v₀ h b t j ω - 1) 0 +
    |oscillation (gridRadius e b) j (gridFlat N t ω)| / (h * b ^ 2)

lemma grid_detect {v₀ h b e L z D : ℝ} {t : Time} {ω : Ω}
    (hn : good (N ω)) (hb : 0 < b) (hh : 0 < h) (he : 0 < e)
    (hl : L ≤ e / 4 * (h * b)) (hw : ω ∈ excessSet N v₀ b 0 t z L D e) :
    ∃ k ∈ Finset.range (gridCount D e), e / 2 ≤
      gridSignal N v₀ h b e t (rightSite z D e b k) ω := by
  obtain ⟨x,y,q,hq,hy,hr,hx⟩ := hw
  rw [zero_add] at hq
  obtain ⟨k,hk,hyj,hj⟩ := grid_mesh he hb hy
  let j := rightSite z D e b k
  have hn' : (j : ℝ) - (y : ℝ) ≤ (gridRadius e b : ℝ) :=
    hj.trans (Nat.le_ceil _)
  have hjy : j - y ≤ (gridRadius e b : ℤ) := by exact_mod_cast hn'
  change y ≤ j at hyj
  have ho := SpatialOscillation.inside (n := gridRadius e b) (x := y) (y := j)
    (gridFlat N t ω) (by omega) (by omega)
  exact ⟨k,hk,grid_force hn hb hh hl hq hr hx hyj hj
    ((le_abs_self _).trans (ho.trans (le_abs_self _)))⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma grid_tilt_mean (hm : Clocks P N) (t : Time) (v₀ h b : ℝ) (j : ℤ) :
    (∫ ω, max (tilted N v₀ h b t j ω - 1) 0 ∂P) =
      ∫ ω, max (tilted N v₀ h b t 0 ω - 1) 0 ∂P := by
  let f := fun x : ℝ => max ((x - (t : ℝ) * v₀) / (h * b ^ 2) - 1) 0
  have hf : Measurable f := by unfold f; fun_prop
  exact ((same_score (bar_inputs hm) .output h t j).comp hf).integral_eq

lemma grid_signal_moment {v₀ h b e C δ : ℝ} {t : Time} (hm : Clocks P N)
    (he : 0 < e) (hb : 1 ≤ b) (hh : 0 < h) (hC : 0 < C)
    (hc : C * Real.sqrt (e / 4 + 1) ≤ δ * (h * b))
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Moment P (fun ω => oscillation n j (gridFlat N t ω)) 1 C (Real.sqrt n))
    (ht : (∫ ω, max (tilted N v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ) (j : ℤ) :
    Integrable (gridSignal N v₀ h b e t j) P ∧
      (∫ ω, gridSignal N v₀ h b e t j ω ∂P) ≤ 2 * δ := by
  have hb' : 0 < b := by linarith
  obtain ⟨hn,hs⟩ := grid_radius he hb
  obtain ⟨_,hi,hmom⟩ := ho _ hn j
  simp only [Real.rpow_one] at hi hmom
  have hit : Integrable (fun ω => max (tilted N v₀ h b t j ω - 1) 0) P :=
    ((tilted_int hm v₀ h b t j).sub (integrable_const 1)).sup (integrable_const 0)
  have hio := hi.div_const (h * b ^ 2)
  refine ⟨hit.add hio,?_⟩
  unfold gridSignal
  rw [integral_add hit hio,grid_tilt_mean hm,integral_div,two_mul]
  refine add_le_add ht ((div_le_iff₀ (by positivity)).mpr ?_)
  calc
    _ ≤ C * Real.sqrt (gridRadius e b) := hmom
    _ ≤ C * (Real.sqrt (e / 4 + 1) * b) := mul_le_mul_of_nonneg_left hs hC.le
    _ ≤ δ * (h * b ^ 2) := by linarith only [mul_le_mul_of_nonneg_right hc hb'.le]

end

section

universe u

variable {L D e ε : ℝ}

private lemma grid_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    {v₀ h b C δ : ℝ} {t : Time} (hm : Clocks P N)
    (he : 0 < e) (hb : 1 ≤ b) (hh : 0 < h) (hC : 0 < C)
    (hl : L ≤ e / 4 * (h * b)) (hc : C * Real.sqrt (e / 4 + 1) ≤ δ * (h * b))
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Moment P (fun ω => oscillation n j (gridFlat N t ω)) 1 C (Real.sqrt n))
    (ht : (∫ ω, max (tilted N v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ) (z : ℝ) :
    e / 2 * P.real (excessSet N v₀ b 0 t z L D e) ≤
      gridCount D e * (2 * δ) := by
  let I := Finset.range (gridCount D e)
  let F := fun k => gridSignal N v₀ h b e t (rightSite z D e b k)
  let E := fun k => {ω | e / 2 ≤ F k ω}
  have hU : P.real (excessSet N v₀ b 0 t z L D e) ≤
      P.real (⋃ k ∈ I, E k) := by
    apply real_event_le
    filter_upwards [search_event hm] with ω hw hr
    obtain ⟨k,hk,hj⟩ := grid_detect hw.1 (zero_lt_one.trans_le hb) hh he hl hr
    exact mem_iUnion₂.mpr ⟨k,hk,hj⟩
  refine (mul_le_mul_of_nonneg_left
    (hU.trans (measureReal_biUnion_finset_le I E)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have hn (k : ℕ) (ω : Ω) : 0 ≤ F k ω := by
    unfold F gridSignal
    exact add_nonneg (le_max_right _ _) (by positivity)
  calc
    _ ≤ ∑ _k ∈ I, 2 * δ := by
      refine Finset.sum_le_sum fun k _ => ?_
      obtain ⟨hi,hmom⟩ := grid_signal_moment hm he hb hh hC hc ho ht (rightSite z D e b k)
      exact (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall (hn k)) hi (e / 2)).trans hmom
    _ = _ := by simp [I,nsmul_eq_mul]

/-- The mesh size and all thresholds are selected before the clock space. -/
lemma grid_estimate_uniform (hF : Spatial.{u})
    (_hL : 0 < L) (_hD : 0 < D) (he : 0 < e) (hε : 0 < ε) :
    ∃ p₀ δ b₀ : ℝ, 1 ≤ p₀ ∧ 0 < δ ∧ 1 ≤ b₀ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts}, Clocks P N →
      ∀ (v₀ h b : ℝ) (t : Time), 1 ≤ (t : ℝ) → b₀ ≤ b → 0 < h → p₀ ≤ h * b →
        (∫ ω, max (tilted N v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ →
        ∀ z : ℝ, P.real (excessSet N v₀ b 0 t z L D e) ≤ ε := by
  obtain ⟨K,hK⟩ := hF
  obtain ⟨C,hC,hO⟩ := spatialOscillation.{u}.1 K 1 le_rfl
  have hN : 0 < (gridCount D e : ℝ) := by unfold gridCount; positivity
  let δ := e * ε / (4 * (gridCount D e : ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨max 1 (max (L / (e / 4)) (C * Real.sqrt (e / 4 + 1) / δ)), δ, 1,
    le_max_left _ _,hδ,le_rfl,?_⟩
  intro Ω _ P _ N hm v₀ h b t ht hb hh hp hmom z
  obtain ⟨hl,hc⟩ := max_le_iff.mp (max_le_iff.mp hp).2
  have hl' := (div_le_iff₀' (by positivity)).mp hl
  have hc' := (div_le_iff₀' hδ).mp hc
  have ho := hO Ω P (gridFlat N t) (hK Ω P N hm t ht)
  apply le_of_mul_le_mul_left _ (show 0 < e / 2 by positivity)
  refine (grid_sum hm he hb hh hC hl' hc' ho hmom z).trans_eq ?_
  unfold δ
  field_simp
  norm_num

lemma grid_estimate {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hm : Clocks P N) (hF : Spatial.{u})
    (hL : 0 < L) (hD : 0 < D) (he : 0 < e) (hε : 0 < ε) :
    ∃ p₀ δ b₀ : ℝ, 1 ≤ p₀ ∧ 0 < δ ∧ 1 ≤ b₀ ∧
      ∀ (v₀ h b : ℝ) (t : Time), 1 ≤ (t : ℝ) → b₀ ≤ b → 0 < h → p₀ ≤ h * b →
        (∫ ω, max (tilted N v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ →
        ∀ z : ℝ, P.real (excessSet N v₀ b 0 t z L D e) ≤ ε := by
  obtain ⟨p,δ,b₀,hp,hδ,hb,H⟩ := grid_estimate_uniform hF hL hD he hε
  exact ⟨p,δ,b₀,hp,hδ,hb,H hm⟩

end

end Excess

end TetrominoDeposition.Sh.Upright.Ratios
