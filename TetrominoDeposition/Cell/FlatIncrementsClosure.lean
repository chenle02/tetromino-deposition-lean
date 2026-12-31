/-
Le Chen. Flat spatial moments from the weighted increments. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FlatIncrementsOrders
public import TetrominoDeposition.Cell.BlockFields
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical Endgame Competition FlatIncrements

universe u

namespace FlatIncrements

lemma diff_eq {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits) (t : Time) (n : ℕ) :
    diff N M t n = diffScore N M t n 0 := rfl

lemma excess_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (M : Ω → Bits) (t : Time) (n : ℕ) (a : ℤ) :
    excess P N M t n a = Competition.hinge P N M t n 0 a := rfl

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Bits}

lemma cast_succ_int (n : ℕ) : (((n+1 : ℕ) : ℤ)) = (n:ℤ) + 1 := by push_cast; rfl

/-- Order 2p at the left site zero, from the two named inputs. -/
lemma even_moment (h : MarkedClocks α P N M) {C Kb : ℕ → ℝ}
    (hw : ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)|) ^ p *
        (excess P N M t (n+1) a - excess P N M t n a)
      (∀ a : ℤ, excess P N M t n a ≤ excess P N M t (n+1) a) ∧
        Summable g ∧ ∑' a, g a ≤ C p * scale P N M t n p)
    (hb : ∀ t : Time, 1 ≤ (t:ℝ) → ∀ p : ℕ, Moment P (diff N M t 1) p (Kb p) 1)
    {t : Time} (ht : 1 ≤ (t:ℝ)) {p : ℕ} (hp : 1 ≤ p) :
    ∀ n, 1 ≤ n → ∫ ω, |diff N M t n ω|^(2*p) ∂P ≤
      growthConstant p (C (2*p-2)) (Kb (2*p)) * (n:ℝ)^p := by
  have hp2 : 2*p-2+2 = 2*p := by omega
  have hexp : (((2*p-2 : ℕ) : ℝ)) / (((2*p-2 : ℕ) : ℝ) + 2) = 1 - (p:ℝ)⁻¹ := by
    have hpr : (1:ℝ) ≤ p := by exact_mod_cast hp
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  have PM := fun (n : ℕ) (hn : 1 ≤ n) => (priceMoments.{u}).2 α Ω P N M h t (n:ℤ) (by exact_mod_cast hn)
  -- the moment of order 2p and its relation to |·|
  have habs : ∀ n, ∫ ω, |diff N M t n ω|^(2*p) ∂P = flatMoment P N M t n (2*p) := fun n => by
    simp only [flatMoment, ← diff_eq, Even.pow_abs (even_two_mul p)]
  have hint : ∀ n, 1 ≤ n → Integrable (fun ω => |diff N M t n ω|^(2*p)) P := fun n hn => by
    simp only [Even.pow_abs (even_two_mul p)]
    exact (PM n hn).2.1 (2*p)
  have hX : ∀ n, 1 ≤ n → Integrable (diff N M t n) P := fun n hn => by
    have := (PM n hn).2.1 1
    simp only [pow_one] at this
    exact this
  have hS1 : ∀ n, 1 ≤ n → Integrable (fun ω => (1 + |diff N M t n ω|)^(2*p)) P := by
    intro n hn
    refine Integrable.mono' (((integrable_const (1:ℝ)).add (hint n hn)).const_mul (2^(2*p)))
      ((by fun_prop : Continuous fun x : ℝ => (1 + |x|)^(2*p)).measurable.comp_aemeasurable
        (hX n hn).aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_pow_le (2*p) _
  have key := growth_of_increments hp (C := C (2*p-2)) (K₁ := Kb (2*p))
    (B := fun n => ∫ ω, |diff N M t n ω|^(2*p) ∂P)
    (S := fun n => ∫ ω, (1 + |diff N M t n ω|)^(2*p) ∂P)
    (d := fun n a => excess P N M t (n+1) a - excess P N M t n a)
    (fun n _ => integral_nonneg fun ω => by positivity)
    (fun n hn => ⟨integral_nonneg fun ω => by positivity, by
      calc ∫ ω, (1 + |diff N M t n ω|)^(2*p) ∂P
          ≤ ∫ ω, 2^(2*p) * (1 + |diff N M t n ω|^(2*p)) ∂P :=
            integral_mono (hS1 n hn) (((integrable_const (1:ℝ)).add (hint n hn)).const_mul _)
              fun ω => one_add_pow_le (2*p) _
        _ = 2^(2*p) * (1 + ∫ ω, |diff N M t n ω|^(2*p) ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hint n hn)]; simp⟩)
    (fun n hn a => sub_nonneg.mpr ((hw t ht n hn (2*p-2)).1 a))
    (fun n hn => by
      have e := (PM n hn).2.2.2.2 (2*p) (even_two_mul p) (by omega)
      simp only [habs, cast_succ_int]
      convert e using 2 with a
      rw [excess_eq, excess_eq, cast_succ_int]
      rfl)
    (fun n hn => (hw t ht n hn (2*p-2)).2.1)
    (fun n hn => by
      have := (hw t ht n hn (2*p-2)).2.2
      simp only [scale, hp2, hexp] at this
      exact this)
    (by
      obtain ⟨-, -, h1⟩ := hb t ht (2*p)
      simp only [Real.one_rpow, mul_one] at h1
      simpa only [Real.rpow_natCast] using h1)
  exact key

end FlatIncrements

/-- The higher-moment step of T:fixed-space, from the two named inputs. `FixedMoments` is not
used: the price identity supplies the moments. -/
theorem flatSpatialFromWeights : FlatSpatialFromWeights.{u} := by
  intro α _ _ ⟨C, hw⟩ ⟨Kb, hb⟩
  refine ⟨fun p => 1 + growthConstant p (C (2*p-2)) (Kb (2*p)), ?_⟩
  intro Ω _ P _ N M h t ht p hp y m hm
  set F := fun (i : ℤ) (ω : Ω) => scoreFromZero N (marks ∘ M) .output 0 i t ω with hF
  have hp1 : 1 ≤ p := by omega
  have hev := even_moment h (hw Ω P N M h) (hb Ω P N M h) ht hp1 m hm
  -- the increment at the left site y has the law of the increment at zero
  have hΦ : Measurable fun X : ScoreField =>
      (X m (initialWindow t) .output 0).1 - (X 0 (initialWindow t) .output 0).1 :=
    (observe_meas .output 0 t m).fst.sub (observe_meas .output 0 t 0).fst
  have hid : IdentDistrib (fun ω => F (y + m) ω - F y ω) (fun ω => F m ω - F 0 ω) P P := by
    have := (score_field_law (cell_inputs h) y).comp hΦ
    simpa [Function.comp_def, shift, scores, scoreFromZero, hF, add_comm] using this
  have hg : Measurable fun x : ℝ => |x|^(2*p) := by fun_prop
  have hid2 := hid.comp hg
  have hsame : (fun ω => |F m ω - F 0 ω|^(2*p)) = fun ω => |diff N M t m ω|^(2*p) := by
    funext ω; simp only [diff, field, hF]; rw [abs_sub_comm]
  have hi0 : Integrable (fun ω => |diff N M t m ω|^(2*p)) P := by
    have := ((priceMoments.{u}).2 α Ω P N M h t (m:ℤ) (by exact_mod_cast hm)).2.1 (2*p)
    simpa only [Even.pow_abs (even_two_mul p), diff_eq] using this
  have hiY : Integrable (fun ω => |F (y + m) ω - F y ω|^(2*p)) P := by
    have := hid2.integrable_iff.mpr (by
      simpa only [Function.comp_def, hsame] using hi0)
    simpa only [Function.comp_def] using this
  have hK : ∫ ω, |F (y + m) ω - F y ω|^(2*p) ∂P ≤
      growthConstant p (C (2*p-2)) (Kb (2*p)) * (m:ℝ)^p := by
    have := hid2.integral_eq
    simp only [Function.comp_def] at this
    rw [this, hsame]
    exact hev
  exact moment_of_even (j := p) (by omega) (by exact_mod_cast hm) hid.aemeasurable_fst hiY hK

end TetrominoDeposition.Cell
