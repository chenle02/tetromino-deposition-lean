/- Le Chen. L1 for T:goe-flat. Mean at every layer and site. -/
module

public import TetrominoDeposition.Goe.GeoLayer.Array
public import TetrominoDeposition.Goe.GeoLayer.Start

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo

lemma geoLaw_mean {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Integrable (fun x : ℝ => x) (geoLaw r) ∧ ∫ x, x ∂geoLaw r = r / (1 - r) := by
  have e : HasSum (fun n : ℕ => ((1-r) * r^n) * n) (r / (1-r)) := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg h0])).mul_left (1-r)
    convert h using 1
    · funext n; ring
    · have := sub_pos.mpr h1
      field_simp
  have pos (n : ℕ) : 0 ≤ (1-r) * r^n :=
    mul_nonneg (sub_nonneg.mpr h1.le) (pow_nonneg h0 _)
  unfold geoLaw
  rw [integrable_sum_dirac_iff (by simp), integral_sum_dirac (by simp)]
  simp only [ENNReal.toReal_ofReal (pos _), Real.norm_natCast, smul_eq_mul]
  exact ⟨e.summable, e.tsum_eq⟩

namespace Layer

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

def Mean (P : Measure Ω) (X : Ω → ℝ) (m : ℝ) : Prop :=
  Integrable X P ∧ (∫ ω, X ω ∂P) = m

variable {X Y : Ω → ℝ} {m n : ℝ}

lemma Mean.inc (h : Mean P X m) (d : Mean P (fun ω => Y ω - X ω) n) :
    Mean P Y (m + n) := by
  have i : Integrable Y P := by
    convert d.1.add h.1 using 1
    funext ω
    exact (sub_add_cancel (Y ω) (X ω)).symm
  exact ⟨i, by rw [← h.2, ← d.2, integral_sub i h.1]; ring⟩

lemma Mean.dec (h : Mean P Y m) (d : Mean P (fun ω => Y ω - X ω) n) :
    Mean P X (m - n) := by
  have i : Integrable X P := by
    convert h.1.sub d.1 using 1
    funext ω
    exact (sub_sub_cancel (Y ω) (X ω)).symm
  exact ⟨i, by rw [← h.2, ← d.2, integral_sub h.1 i]; ring⟩

lemma edge_mean {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (d : HasLaw X (geoLaw r) P) :
    Mean P X (r / (1-r)) :=
  ⟨d.integrable (geoLaw_mean h0.le h1).1, d.integral_eq.trans (geoLaw_mean h0.le h1).2⟩

end Layer

open Layer

/-- Move vertically from the pin, then in either direction along the terminal row. -/
theorem geoRowMean : GeoRowMean := by
  intro a b hR Ω _ P _ W η h l i
  let F := fun (k : ℕ) (j : ℤ) ω => rows (W ω) (η ω) k j
  let A := a / (1-a)
  let B := b / (1-b)
  have first (k : ℕ) (j : ℤ) : Mean P (fun ω => F (k+1) j ω - F k j ω) A :=
    edge_mean hR.1 hR.2.1 ((Layer.edge_laws hR h k).first j)
  have second (j : ℤ) : Mean P (fun ω => F (l+1) j ω - F l (j+1) ω) B :=
    edge_mean hR.2.2.1 hR.2.2.2.1 ((Layer.edge_laws hR h l).second j)
  have origin (k : ℕ) : Mean P (F k 0) (k * A) := by
    induction k with
    | zero => simp [Mean, F, rows, h.pinned]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ih.inc (first k 0)
  change Mean P (F l i) (l * A + i * (A - B))
  induction i using Int.induction_on with
  | zero => simpa using origin l
  | succ n ih =>
    have hx := (ih.inc (first l n)).dec (second n)
    convert hx using 1
    push_cast
    ring
  | pred n ih =>
    have d := second (-(n : ℤ) - 1)
    rw [sub_add_cancel] at d
    have hx := (ih.inc d).dec (first l (-(n : ℤ) - 1))
    convert hx using 1
    push_cast
    ring

end TetrominoDeposition.Goe.Geo
