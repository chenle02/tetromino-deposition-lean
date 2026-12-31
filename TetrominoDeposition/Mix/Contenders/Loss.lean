/-
Le Chen. The proof of `LossSupply`, L:mix-a53 with constants common to
all fractions. The least cost over a slab of the film has the law of t g less the largest free
score from zero, divided by d. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Contenders.LossShort
public import TetrominoDeposition.Mix.Contenders.LossFilm
public import TetrominoDeposition.Shells.Selected.DeficitRange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix.Contenders

open Ages (Diagram)
open Cell (AxisZ)
open Shells

universe v

/-- **L:mix-a53**, uniform over the fraction. -/
theorem lossSupply : LossSupply.{v} := by
  intro hS hR hO hT hD
  obtain ⟨c, K, d₀, e, rate, t₀, hc, hK, hd₀, he, hrate, ht₀, H⟩ := short_loss hS hR hO hT hD
  refine ⟨min c e, max K 1, d₀, rate, t₀, lt_min hc he, le_max_right _ _, hd₀, hrate, ht₀,
    fun S _ X t A ht hA => ?_⟩
  obtain ⟨⟨m1, m2⟩, H⟩ := H S X t A ht hA
  have hA0 : 0 < A := one_pos.trans_le hA.1
  refine ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hA0.le).trans m1,
    m2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0.le)⟩, fun a _ J hJ => ?_⟩
  have := X.prob
  have hα : (0:ℝ) < X.α := X.pos
  have hd : 0 < X.d := X.d_pos
  have hT0 : 0 < t / X.α := div_pos (one_pos.trans_le (ht₀.trans ht)) hα
  obtain ⟨G, hG, law, hx⟩ := slab_heights (α := X.α) X.pos X.clocks hT0 a
  let F := hJ.2.1.toFinset
  have mem (j : ℤ) : j ∈ F ↔ j ∈ J := Set.Finite.mem_toFinset _
  have hF : F.Nonempty := hJ.1.imp fun i hi => (mem i).2 hi
  let v₀ := Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0
  let Φ : (ℤ → ℝ) → ℝ := fun h => v₀ * (t / X.α) - F.sup' hF h
  have mΦ : Measurable Φ := by
    have e : (fun h : ℤ → ℝ => F.sup' hF h) = F.sup' hF fun j (h : ℤ → ℝ) => h j := by
      funext h
      exact (Finset.sup'_apply (C := fun _ : ℤ → ℝ => ℝ) hF (fun j h => h j) h).symm
    have mS : Measurable fun h : ℤ → ℝ => F.sup' hF h := by
      rw [e]
      exact Finset.measurable_sup' hF fun j _ => measurable_pi_apply j
    exact measurable_const.sub mS
  have mG : Measurable fun (Y : AxisZ) i => G i Y := Measurable.of_eval fun i => (hG i).1
  obtain ⟨h1, h2⟩ := H F hF fun i hi j hj => hJ.2.2.2 i ((mem i).1 hi) j ((mem j).1 hj)
  -- the cost in sticky units
  have cost (ω : S) : X.d * Φ (fun i =>
      Cell.scoreFromZero X.N (Cell.marks ∘ X.B) .output 0 i (t / X.α).toNNReal ω) =
        t * X.speed 0 - topScore X t F hF ω := by
    have e : topScore X t F hF ω = X.d * F.sup' hF (fun i =>
        Cell.scoreFromZero X.N (Cell.marks ∘ X.B) .output 0 i (t / X.α).toNNReal ω) -
          X.drift * t := by
      have mono : Monotone fun x : ℝ => X.d * x - X.drift * t := fun x y h =>
        sub_le_sub_right (mul_le_mul_of_nonneg_left h hd.le) _
      rw [topScore]
      simp only [score_count]
      exact (Finset.apply_sup'_eq_sup'_comp hF (fun x : ℝ => X.d * x - X.drift * t)
        fun x y => mono.map_sup x y).symm
    have hq : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt hα.le).symm
    rw [e]
    simp only [Φ, Diagram.speed, zero_div]
    change X.d * (v₀ * (t / X.α) - _) = t * (v₀ / X.d - X.drift) - _
    rw [hq]
    field_simp
    ring
  have same := law.comp (u := fun h => Real.exp (-rate * (X.d * Φ h) / A)) (by fun_prop)
  have form (ω : S) : Real.exp (-rate * (X.d * Φ (fun i =>
      Cell.scoreFromZero X.N (Cell.marks ∘ X.B) .output 0 i (t / X.α).toNNReal ω)) / A) =
        Real.exp (-rate * ((t * X.speed 0 - topScore X t F hF ω) / A)) := by
    rw [cost, mul_div_assoc]
  refine ⟨fun Y => Φ fun i => G i Y, mΦ.comp mG, ?_, ?_, ?_, ?_⟩
  · intro Y Z hY hZ hYZ
    have : (fun i => G i Y) = fun i => G i Z := funext fun i => (hG i).2 Y Z hY hZ hYZ
    change Φ _ = Φ _
    rw [this]
  · filter_upwards [hx] with ω hω
    obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_sup' hF fun i => G i (film X ω)
    exact Selected.deficit_least hω ⟨j, (mem j).1 hj, ej⟩
      (fun i hi => Finset.le_sup' (fun i => G i (film X ω)) ((mem i).2 hi)) v₀
  · refine same.integrable_iff.2 (h1.congr (Eventually.of_forall fun ω => ?_))
    exact (form ω).symm
  · refine (same.integral_eq.trans (integral_congr_ae
      (Eventually.of_forall fun ω => form ω))).trans_le (h2.trans ?_)
    exact Real.exp_le_exp.2 (neg_le_neg (min_le_right _ _))

end TetrominoDeposition.Mix.Contenders
