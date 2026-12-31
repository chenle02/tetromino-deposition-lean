/-
Le Chen. The upper half of L:mix-bins. The middle part is joined to the two bins by L:mix-a36
over a small part of the time at each end, whose cost is a small multiple of M A. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Bins.Middle
public import TetrominoDeposition.Mix.Bins.Windows
public import TetrominoDeposition.Mix.JoinsTarget
import TetrominoDeposition.Mix.Ordinary.Shape
import TetrominoDeposition.Shells.Costs.UpperBins
import TetrominoDeposition.Cell.QuietCut

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Ordinary (physical_le physical_lt between_upper between_lower piece_three)
open Shells.Costs (block_choice window_index failure_sum)
open Shells.Dual (phi)

universe v

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

lemma connects_mono {e f K K' : ℝ} {x y : ℤ} (h : Connects X e f x y K ω) (hK : K ≤ K') :
    Connects X e f x y K' ω := fun w h₁ h₂ => by
  obtain ⟨q, V, hp, hc⟩ := h w h₁ h₂
  exact ⟨q, V, hp, hc.trans hK⟩

/-- A path of the scores between two joins. -/
lemma connects_three {e a b f K₁ K₂ K₃ : ℝ} {x x₀ x' y q : ℤ} {cs : List ℤ} (he : 0 ≤ e)
    (hea : e < a) (hab : a < b) (hbf : b < f) (qa : ∀ i, ¬ring (X.N ω) i (X.physical a))
    (qb : ∀ i, ¬ring (X.N ω) i (X.physical b)) (h₁ : Connects X b f x x₀ K₁ ω)
    (h₂ : runs X ω a b cs x' x₀ q) (hc : pathCost X (b - a) q ≤ K₂)
    (h₃ : Connects X e a x' y K₃ ω) : Connects X e f x y (K₁ + K₂ + K₃) ω := by
  intro w hl hu
  have hw : Between X e f w := ⟨hl, hu⟩
  have ha : 0 ≤ a := he.trans hea.le
  let m : Set Time := Ioc (X.physical a) (X.physical b)
  have hm : Between X a b m := ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
  have hmw : m ⊆ w := fun u hu => hl ⟨(physical_le X hea.le).trans_lt hu.1,
    hu.2.trans_lt (physical_lt X (ha.trans hab.le) hbf)⟩
  obtain ⟨V₂, k₂⟩ := (piece_iff_runs hm qa qb).2 ⟨cs, h₂⟩
  have b₁ := between_upper hw hm hea.le hab.le
  have b₃ := between_lower hw hm hab.le hbf.le
  obtain ⟨q₁, V₁, k₁, c₁⟩ := h₁ _ b₁.1 b₁.2
  obtain ⟨q₃, V₃, k₃, c₃⟩ := h₃ _ b₃.1 b₃.2
  obtain ⟨V, k⟩ := piece_three hw hm hmw ha hab hea.le hbf.le k₁ k₂ k₃
  refine ⟨_, V, k, ?_⟩
  unfold pathCost at hc
  push_cast
  linarith

end OneSample

/-- The dual cost between the centres and between two sites of the bins. -/
lemma centre_cost {S : Type v} [MeasurableSpace S] {X : Diagram S} {r A D P₀ ξ M : ℝ}
    (h : Slopes X r A (D + 2) P₀) (hξ : 0 < ξ) (hM : 1 ≤ M) (hP : 8 * P₀ / ξ ≤ M)
    {z₁ z₂ x y : ℝ} (hz : |z₁ - z₂| ≤ D * M * A ^ 2) (hx : |x - z₂| ≤ A ^ 2)
    (hy : |y - z₁| ≤ A ^ 2) :
    0 ≤ phi X.speed ((z₁ - z₂) / (M * r)) ∧ M * r * phi X.speed ((z₁ - z₂) / (M * r)) ≤
      M * r * phi X.speed ((x - y) / (M * r)) + ξ / 4 * M * A := by
  have hA := h.A_pos
  have hr := h.r_pos
  have hM0 : 0 < M := by linarith
  have hMA : 0 < M * A ^ 2 := by positivity
  have hW : A ^ 2 ≤ M * A ^ 2 := le_mul_of_one_le_left (by positivity) hM
  set u := (z₁ - z₂) / (M * A ^ 2) with hu
  set u' := (y - x) / (M * A ^ 2) with hu'
  have hd : |(z₁ - z₂) - (y - x)| ≤ 2 * A ^ 2 := by
    have e₁ : (z₁ - z₂) - (y - x) = (x - z₂) - (y - z₁) := by ring
    rw [e₁]
    exact (abs_sub _ _).trans (by linarith)
  have b₁ : |u| ≤ D + 2 := by
    rw [hu, abs_div, abs_of_pos hMA, div_le_iff₀ hMA]
    linarith
  have b₂ : |u'| ≤ D + 2 := by
    rw [hu', abs_div, abs_of_pos hMA, div_le_iff₀ hMA]
    have e₁ : y - x = (z₁ - z₂) - ((z₁ - z₂) - (y - x)) := by ring
    rw [e₁]
    refine (abs_sub _ _).trans ?_
    linarith
  have b₃ : |u - u'| ≤ 2 / M := by
    rw [hu, hu', ← sub_div, abs_div, abs_of_pos hMA, div_le_iff₀ hMA]
    refine hd.trans (le_of_eq ?_)
    field_simp
  have e₁ : u * A ^ 2 / r = (z₁ - z₂) / (M * r) := by rw [hu]; field_simp
  have e₂ : -u' * A ^ 2 / r = (x - y) / (M * r) := by rw [hu']; field_simp; ring
  have h₀ := h.phi_nonneg b₁
  have h₁ := h.phi_move b₁ b₂
  have h₂ := h.phi_neg (x := -u') (by rwa [abs_neg])
  rw [neg_neg, e₂] at h₂
  rw [e₁] at h₀ h₁
  refine ⟨nonneg_of_mul_nonneg_right h₀ hr, ?_⟩
  have h₃ : P₀ * |u - u'| * A ≤ ξ / 4 * A := by
    refine mul_le_mul_of_nonneg_right ?_ hA.le
    have hP0 := one_pos.trans_le h.P_ge
    refine (mul_le_mul_of_nonneg_left b₃ hP0.le).trans ?_
    rw [div_le_iff₀ hξ] at hP
    rw [← mul_div_assoc, div_le_iff₀ hM0]
    linarith
  have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) hM0.le
  linarith

/-- The scale at a length between r and 2 r. -/
lemma scale_near (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r r' A : ℝ),
      r₀ ≤ r → r ≤ r' → r' ≤ 2 * r → IsScale X r A →
        ∃ A', IsScale X r' A' ∧ A ≤ A' ∧ A' ≤ 2 * A ∧ A' ^ 2 ≤ 2 * A ^ 2 := by
  obtain ⟨_, _, s₀, -, -, hs₀, H₁⟩ := HS
  obtain ⟨_, _, _, t₀, -, -, -, -, ht₀, H₂⟩ := HP
  refine ⟨max s₀ t₀, hs₀.trans (le_max_left _ _), fun S _ X r r' A hr hrr hr2 hA => ?_⟩
  have h₁ : s₀ ≤ r := (le_max_left _ _).trans hr
  have h₂ : t₀ ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hA0 : 0 < A := one_pos.trans_le hA.1
  obtain ⟨A', hA', -⟩ := (H₁ S X r' (h₁.trans hrr)).1
  have g := Ordinary.scale_grows hr0.le hrr hA hA'
  have k := (H₂ S X r r' A A' h₂ hrr hA hA').2.2
  have hq : r' / r ≤ 2 := (div_le_iff₀ hr0).2 hr2
  have k₂ : A' ^ 2 ≤ 2 * A ^ 2 := by
    have h₃ := pow_le_pow_left₀ (div_nonneg (hA0.le.trans g) hA0.le) k 2
    rw [Real.sq_sqrt (div_nonneg (hr0.le.trans hrr) hr0.le), div_pow,
      div_le_iff₀ (by positivity)] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_right hq (by positivity))
  refine ⟨A', hA', g, ?_, k₂⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  have : 0 ≤ A ^ 2 := by positivity
  linarith

theorem upper (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v})
    (HT : UniformCostTilted.{v}) (HM : UniformTiltedMean.{v}) (HJ : UniformLongJoins.{v})
    {D ξ : ℝ} (hD : 0 < D) (hξ : 0 < ξ) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A M e z₁ z₂ : ℝ), r₀ ≤ r → M₀ ≤ M →
        IsScale X r A → 0 ≤ e → |z₁ - z₂| ≤ D * M * A ^ 2 →
          X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z₂| ≤ A ^ 2 → |(y:ℝ) - z₁| ≤ A ^ 2 →
            Connects X e (e + M * r) x y
              (M * r * phi X.speed (((x:ℝ) - y) / (M * r)) + ξ * M * A) ω} ≤
            C * Real.exp (-(c * M ^ ν)) := by
  obtain ⟨c₁, ν₁, hc₁, hν₁, -, HJ⟩ := HJ
  obtain ⟨C₁, r₁, hC₁1, hr₁, hJ⟩ := HJ (2 * D + 3) (by linarith)
  have hC₁ : 0 < C₁ := by linarith
  let θ := min (1/4) (ξ / (8 * C₁))
  have hθ₀ : 0 < θ := by positivity
  have hθ : θ ≤ 1/4 := min_le_left _ _
  have hθC : 2 * (C₁ * θ) ≤ ξ / 4 := by
    have h1 : C₁ * θ ≤ C₁ * (ξ / (8 * C₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le
    rw [show C₁ * (ξ / (8 * C₁)) = ξ / 8 by field_simp] at h1
    linarith
  let η := min (ξ / 8) (θ / 2)
  have hη₀ : 0 < η := by positivity
  have hη₁ : 2 * η ≤ ξ / 4 := by linarith [min_le_left (ξ / 8) (θ / 2)]
  have hη₂ : 2 * η ≤ θ := by linarith [min_le_right (ξ / 8) (θ / 2)]
  obtain ⟨m, c₂, n₀, r₂, hm, hc₂, hr₂, hmid⟩ :=
    middle HS HP HT HM (Q := 2 * (D + 2)) (by linarith) hη₀
  obtain ⟨P₀, r₃, hP₀, hr₃, hgrow⟩ := growth HS HP (Q := D + 2) (by linarith)
  obtain ⟨r₄, hr₄, hnear⟩ := scale_near HS HP
  have hm₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C, c, ν, hC, hc, hν, hsum⟩ := failure_sum hC₁ hc₁ hc₂ hθ₀ hν₁ hm
  refine ⟨C, c, ν, max (max (1/θ) (2 * m)) (max (4 * m * n₀) (8 * P₀ / ξ)),
    max (max r₁ r₂) (max r₃ r₄), hC, hc, hν, ?_, ?_, ?_⟩
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    linarith
  · exact hr₂.trans ((le_max_right _ _).trans (le_max_left _ _))
  intro S _ X r A M e z₁ z₂ hr hM hA he hz
  have hM₁ : 1 ≤ θ * M := by
    have := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
    rw [div_le_iff₀ hθ₀] at this
    linarith
  have hM₂ : 2 * m ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM₃ : 4 * m * n₀ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM₄ : 8 * P₀ / ξ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM₅ : 1 ≤ M := by linarith
  have hM₀ : 0 < M := by linarith
  have hrr₁ : r₁ ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hrr₂ : r₂ ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hrr₃ : r₃ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hrr₄ : r₄ ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hsl := hgrow S X r A hrr₃ hA
  have hA0 := hsl.A_pos
  have hr' : 0 < r := hsl.r_pos
  have hMr : 0 < M * r := by positivity
  set W := A ^ 2 with hW
  have hW₁ : 1 ≤ W := one_le_pow₀ hA.1
  have hW₀ : 0 < W := by linarith
  obtain ⟨n, s, hn₁, hn₂, hn₃, hs₁, hs₂, hT⟩ := block_choice hm hθ₀ hθ hM₂ hr'
  obtain ⟨B, hB, hAB, hB₂, hBB⟩ := hnear S X r s A hrr₄ hs₁ hs₂ hA
  have hs₀ : (0:ℝ) < s := by linarith
  have hB0 : 0 < B := by linarith
  -- the velocity between the centres
  let q₀ := (z₁ - z₂) / (M * r)
  let T := (1 - 2 * θ) * M * r
  let w := q₀ * s / B ^ 2
  have hT0 : 0 < T := by
    have : 0 < 1 - 2 * θ := by linarith
    positivity
  have hTq : T * q₀ = (1 - 2 * θ) * (z₁ - z₂) := by
    simp only [T, q₀]
    field_simp
  have hw₁ : w * B ^ 2 / s = q₀ := by
    simp only [w]
    field_simp
  have hw₂ : (n:ℝ) * m * w * B ^ 2 = T * q₀ := by
    have h1 : (n:ℝ) * m * w * B ^ 2 = n * (m * s) * q₀ := by
      simp only [w]
      field_simp
    rw [h1, hT]
  have hwQ : |w| ≤ 2 * (D + 2) := by
    have h1 : |q₀| ≤ D * W / r := by
      simp only [q₀]
      rw [abs_div, abs_of_pos hMr, div_le_div_iff₀ hMr hr']
      calc |z₁ - z₂| * r ≤ D * M * W * r := mul_le_mul_of_nonneg_right hz hr'.le
        _ = _ := by ring
    simp only [w]
    rw [abs_div, abs_mul, abs_of_pos hs₀, abs_of_pos (show 0 < B ^ 2 by positivity),
      div_le_iff₀ (by positivity)]
    have h2 : W ≤ B ^ 2 := pow_le_pow_left₀ hA0.le hAB 2
    calc |q₀| * s ≤ D * W / r * (2 * r) := mul_le_mul h1 hs₂ hs₀.le (by positivity)
      _ = 2 * D * W := by field_simp
      _ ≤ 2 * (D + 2) * B ^ 2 := mul_le_mul (by linarith) h2 hW₀.le (by linarith)
  let x₀ : ℤ := ⌊z₂⌋
  have hx₀ : |(x₀:ℝ) - z₂| ≤ 1 := by
    have h₁ := Int.floor_le z₂
    have h₂ := Int.lt_floor_add_one z₂
    exact abs_le.2 ⟨by simp only [x₀]; linarith, by simp only [x₀]; linarith⟩
  -- the ages of the two cuts
  let a := e + θ * M * r
  let b := a + n * (m * s)
  have hbT : b = a + T := by simp only [b, hT, T]
  have hbf : b + θ * M * r = e + M * r := by rw [hbT]; simp only [a, T]; ring
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hθMr : 0 < θ * M * r := by positivity
  -- the three kinds of failure
  let ζ : ℤ → ℝ := fun k => z₂ + T * q₀ + k * W
  let E₁ : Set S := (joinsBins X b (b + θ * M * r) A (C₁ * (θ * M) * A) z₂ z₂)ᶜ
  let E₂ : Set S := {ω | ¬ ∃ (cs : List ℤ) (x q : ℤ), runs X ω a (a + n * (m * s)) cs x x₀ q ∧
    |(x:ℝ) - x₀ - n * m * w * B ^ 2| ≤ η * (n * m) * B ^ 2 ∧ pathCost X (n * (m * s)) q ≤
      n * m * (s * phi X.speed (w * B ^ 2 / s)) + η * (n * m) * B}
  let E₃ : ℤ → Set S := fun k =>
    (joinsBins X e (e + θ * M * r) A (C₁ * (θ * M) * A) z₁ (ζ k))ᶜ
  let L : ℤ := ⌊θ * M⌋ + 2
  let G := Finset.Icc (-L) L
  have hL : (L:ℝ) ≤ θ * M + 2 := by
    have := Int.floor_le (θ * M)
    simp only [L]
    push_cast
    linarith
  have hL₀ : 0 ≤ L := by
    have : 0 ≤ ⌊θ * M⌋ := Int.floor_nonneg.2 (by linarith)
    simp only [L]
    omega
  have p₁ : X.law.real E₁ ≤ C₁ * Real.exp (-(c₁ * (θ * M) ^ ν₁)) :=
    hJ S X r A (θ * M) b z₂ z₂ hrr₁ hM₁ hA hb0 (by rw [sub_self, abs_zero]; positivity)
  have p₃ : ∀ k ∈ G, X.law.real (E₃ k) ≤ C₁ * Real.exp (-(c₁ * (θ * M) ^ ν₁)) := by
    intro k hk
    refine hJ S X r A (θ * M) e z₁ (ζ k) hrr₁ hM₁ hA he ?_
    have hk₁ : |(k:ℝ)| ≤ θ * M + 2 := by
      refine le_trans ?_ hL
      rw [← Int.cast_abs]
      exact_mod_cast abs_le.2 (Finset.mem_Icc.1 hk)
    have e₁ : z₁ - ζ k = 2 * θ * (z₁ - z₂) - k * W := by simp only [ζ]; rw [hTq]; ring
    rw [e₁]
    calc _ ≤ |2 * θ * (z₁ - z₂)| + |(k:ℝ) * W| := abs_sub _ _
      _ = 2 * θ * |z₁ - z₂| + |(k:ℝ)| * W := by
        rw [abs_mul, abs_mul (k:ℝ), abs_of_pos hW₀, abs_of_pos (by positivity : 0 < 2 * θ)]
      _ ≤ 2 * θ * (D * M * W) + (θ * M + 2) * W := by gcongr
      _ ≤ 2 * θ * (D * M * W) + (3 * (θ * M)) * W := by gcongr; linarith
      _ = _ := by ring
  have p₂ : X.law.real E₂ ≤ 3 * Real.exp (-(c₂ * n)) := by
    have h₁ : n₀ ≤ n := le_trans ((le_div_iff₀ (by positivity)).2 (by linarith)) hn₂
    exact hmid S X s B w a n x₀ (hrr₂.trans hs₁) hB hwQ ha0 h₁
  -- outside the failures
  have incl : X.law.real {ω | ¬ ∀ x y : ℤ, |(x:ℝ) - z₂| ≤ W → |(y:ℝ) - z₁| ≤ W →
      Connects X e (e + M * r) x y
        (M * r * phi X.speed (((x:ℝ) - y) / (M * r)) + ξ * M * A) ω} ≤
      X.law.real ((E₁ ∪ E₂) ∪ ⋃ k ∈ G, E₃ k) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_all_iff.2 fun i => quiet_at X.clocks.1 i (X.physical a),
      ae_all_iff.2 fun i => quiet_at X.clocks.1 i (X.physical b)] with ω qa qb hbad
    by_contra hn
    rw [mem_union, mem_union, not_or, not_or] at hn
    obtain ⟨⟨g₁, g₂⟩, g₃⟩ := hn
    have g₁ := notMem_compl_iff.1 g₁
    obtain ⟨cs, x', q, hrun, hd₁, hd₂⟩ := not_not.1 g₂
    refine hbad fun x y hx hy => ?_
    rw [hw₂] at hd₁
    rw [hw₁] at hd₂
    have hnm : (0:ℝ) ≤ n * m := by positivity
    have hd₃ : |(x':ℝ) - x₀ - T * q₀| ≤ θ * M * W := by
      refine hd₁.trans ?_
      calc η * (n * m) * B ^ 2 ≤ η * M * (2 * W) := by gcongr
        _ = 2 * η * (M * W) := by ring
        _ ≤ θ * (M * W) := by gcongr
        _ = _ := by ring
    let y' : ℝ := (x':ℝ) - (z₂ + T * q₀)
    have hy' : |y'| ≤ (θ * M + 1) * W := by
      have e₁ : y' = ((x₀:ℝ) - z₂) + (x' - x₀ - T * q₀) := by simp only [y']; ring
      rw [e₁]
      refine (abs_add_le _ _).trans ?_
      linarith only [hx₀.trans hW₁, hd₃]
    obtain ⟨k, hk₃, hk₁⟩ := window_index hW₀ hy'
    have hk₂ : |(x':ℝ) - ζ k| ≤ W := by
      have e₁ : (x':ℝ) - ζ k = y' - k * W := by simp only [y', ζ]; ring
      rwa [e₁]
    have g₃ : ω ∉ E₃ k := fun hh => g₃ (mem_biUnion hk₃ hh)
    have g₃ := notMem_compl_iff.1 g₃
    have j₁ := g₁ x x₀ hx (hx₀.trans hW₁)
    have j₃ := g₃ x' y hk₂ hy
    rw [hbf] at j₁
    have hba : b - a = n * (m * s) := by simp only [b]; ring
    have hd₄ : pathCost X (b - a) q ≤
        n * m * (s * phi X.speed q₀) + η * (n * m) * B := by
      rw [hba]
      exact hd₂
    have j := connects_three he (by simp only [a]; linarith) (by rw [hbT]; linarith)
      (by linarith) qa qb j₁ hrun hd₄ j₃
    refine connects_mono j ?_
    -- the total cost
    obtain ⟨hφ₀, h₁⟩ := centre_cost hsl hξ hM₅ hM₄ hz hx hy
    have h₂ : n * m * (s * phi X.speed q₀) + η * (n * m) * B ≤
        M * r * phi X.speed q₀ + 2 * η * (M * A) := by
      refine add_le_add ?_ ?_
      · have h3 : T ≤ M * r := by
          simp only [T]
          linarith only [mul_pos hθ₀ hMr]
        calc _ = n * (m * s) * phi X.speed q₀ := by ring
          _ ≤ _ := by
            rw [hT]
            exact mul_le_mul_of_nonneg_right h3 hφ₀
      · calc η * (n * m) * B ≤ η * M * (2 * A) := by gcongr
          _ = _ := by ring
    have hMA : 0 < M * A := by positivity
    have h₃ : 2 * η * (M * A) ≤ ξ / 4 * (M * A) := mul_le_mul_of_nonneg_right hη₁ hMA.le
    have h₄ : 2 * (C₁ * θ) * (M * A) ≤ ξ / 4 * (M * A) := mul_le_mul_of_nonneg_right hθC hMA.le
    have h₅ : 0 ≤ ξ * (M * A) := by positivity
    linarith only [h₁, h₂, h₃, h₄, h₅]
  -- the total probability
  have hcard : (G.card:ℝ) ≤ 7 * M := by
    have h₁ : (G.card:ℤ) = 2 * L + 1 := by
      simp only [G, Int.card_Icc]
      omega
    have h₂ : (G.card:ℝ) = 2 * L + 1 := by exact_mod_cast h₁
    rw [h₂]
    linarith only [hL, mul_le_mul_of_nonneg_right hθ hM₀.le, hM₅]
  calc _ ≤ X.law.real ((E₁ ∪ E₂) ∪ ⋃ k ∈ G, E₃ k) := incl
    _ ≤ (X.law.real E₁ + X.law.real E₂) + ∑ k ∈ G, X.law.real (E₃ k) :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
          (measureReal_biUnion_finset_le _ _))
    _ ≤ (C₁ * Real.exp (-(c₁ * (θ * M) ^ ν₁)) + 3 * Real.exp (-(c₂ * n))) +
          ∑ _k ∈ G, C₁ * Real.exp (-(c₁ * (θ * M) ^ ν₁)) :=
        add_le_add (add_le_add p₁ p₂) (Finset.sum_le_sum p₃)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact hsum M n G.card hM₅ hM₁ hn₂ (Nat.cast_nonneg _) hcard

end TetrominoDeposition.Mix.Bins
