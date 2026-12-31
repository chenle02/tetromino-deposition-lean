/-
Le Chen. The tilted gain and flat oscillation tested at one grid point. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.GridMesh
public import TetrominoDeposition.Cell.PhysicalExcess.GridExchange
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical Gaussian Endgame

variable {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits}

def gridFlat (N : Ω → Counts) (M : Ω → Bits) (t : Time) (ω : Ω) : Profile ℝ :=
  fun i => scoreFromZero N (marks ∘ M) .output 0 i t ω

/-- Center each oscillation at the grid point itself, so only the mesh length
enters its radius. -/
def gridSignal (N : Ω → Counts) (M : Ω → Bits) (v₀ h b e : ℝ) (t : Time) (j : ℤ)
    (ω : Ω) : ℝ :=
  max (tilted N M v₀ h b t j ω - 1) 0 +
    |oscillation (gridRadius e b) j (gridFlat N M t ω)| / (h * b ^ 2)

lemma grid_detect {v₀ h b e L z D : ℝ} {t : Time} {ω : Ω}
    (hn : good (N ω)) (hb : 0 < b) (hh : 0 < h) (he : 0 < e)
    (hl : L ≤ e / 4 * (h * b)) (hw : ω ∈ physicalExcessSet N M v₀ b 0 t z L D e) :
    ∃ k ∈ Finset.range (gridCount D e), e / 2 ≤
      gridSignal N M v₀ h b e t (rightSite z D e b k) ω := by
  obtain ⟨x,y,q,hq,hy,hr,hx⟩ := hw
  rw [zero_add] at hq
  obtain ⟨k,hk,hyj,hj⟩ := grid_mesh he hb hy
  let j := rightSite z D e b k
  have hn' : (j : ℝ) - (y : ℝ) ≤ (gridRadius e b : ℝ) :=
    hj.trans (Nat.le_ceil _)
  have hjy : j - y ≤ (gridRadius e b : ℤ) := by exact_mod_cast hn'
  change y ≤ j at hyj
  have ho := SpatialOscillation.inside (n := gridRadius e b) (x := y) (y := j)
    (gridFlat N M t ω) (by omega) (by omega)
  exact ⟨k,hk,grid_force hn hb hh hl hq hr hx hyj hj
    ((le_abs_self _).trans (ho.trans (le_abs_self _)))⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α : unitInterval}

lemma grid_tilt_mean (hm : MarkedClocks α P N M) (t : Time) (v₀ h b : ℝ) (j : ℤ) :
    (∫ ω, max (tilted N M v₀ h b t j ω - 1) 0 ∂P) =
      ∫ ω, max (tilted N M v₀ h b t 0 ω - 1) 0 ∂P := by
  let f := fun x : ℝ => max ((x - (t : ℝ) * v₀) / (h * b ^ 2) - 1) 0
  have hf : Measurable f := by unfold f; fun_prop
  exact ((same_score (cell_inputs hm) .output h t j).comp hf).integral_eq

lemma grid_signal_moment {v₀ h b e C δ : ℝ} {t : Time} (hm : MarkedClocks α P N M)
    (he : 0 < e) (hb : 1 ≤ b) (hh : 0 < h) (hC : 0 < C)
    (hc : C * Real.sqrt (e / 4 + 1) ≤ δ * (h * b))
    (ho : ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
      Moment P (fun ω => oscillation n j (gridFlat N M t ω)) 1 C (Real.sqrt n))
    (ht : (∫ ω, max (tilted N M v₀ h b t 0 ω - 1) 0 ∂P) ≤ δ) (j : ℤ) :
    Integrable (gridSignal N M v₀ h b e t j) P ∧
      (∫ ω, gridSignal N M v₀ h b e t j ω ∂P) ≤ 2 * δ := by
  have hb' : 0 < b := by linarith
  obtain ⟨hn,hs⟩ := grid_radius he hb
  obtain ⟨_,hi,hmom⟩ := ho _ hn j
  simp only [Real.rpow_one] at hi hmom
  have hit : Integrable (fun ω => max (tilted N M v₀ h b t j ω - 1) 0) P :=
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

end TetrominoDeposition.Cell.PhysicalExcess
