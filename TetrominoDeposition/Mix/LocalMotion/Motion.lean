/-
Le Chen. The motion test on a local cover, from the upper bound on the speed
and the spatial test for every slope. The box of scale 0 also holds the straight and depth tests
of the last r units.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.LocalBox
public import TetrominoDeposition.Mix.LocalMotion.Absorb
public import TetrominoDeposition.Mix.LocalMotion.Plain
public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section

open Function Set MeasureTheory

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Counts Time)
open Ages (Diagram)

universe v

/-- The speed is a function of the fraction. -/
lemma speed_choice (α : unitInterval) : ∃ sp : ℝ → ℝ,
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → X.speed = sp := by
  by_cases h : ∃ (S : Type v) (_ : MeasurableSpace S) (X : Diagram S), X.α = α
  · obtain ⟨S, _, X, hX⟩ := h
    exact ⟨X.speed, fun S' _ X' hX' => Diagram.speed_same X' X (hX'.trans hX.symm)⟩
  · exact ⟨fun _ => 0, fun S _ X hX => (h ⟨S, _, X, hX⟩).elim⟩

/-- **The local cover of the motion test of L:mix-a12.** -/
theorem motionCover_of (hU : UniformSpeedUpper.{v}) (hs : UniformSpatialSlope.{v}) :
    UniformMotionCover.{v} := by
  obtain ⟨m, a, hm, hm1, ha, hslope⟩ := slope_choice hU
  obtain ⟨p, hp, H⟩ := spatial_boxes hs
  obtain ⟨K, A, c₂, hK, hA, hc₂, L⟩ := local_tail.{v}
  obtain ⟨C₂, hC₂, hab⟩ := absorb hA hc₂ two_pos hK
  refine ⟨(1 + a) * (p + 4), by positivity, fun om h0 h1 => ?_⟩
  obtain ⟨C₁, c₁, hC₁, hc₁, G⟩ := H om h0 h1
  let c₀ := min c₁ (c₂ / 2)
  have hc₀ : 0 < c₀ := lt_min hc₁ (by positivity)
  refine ⟨C₁ + C₂, c₀ * (m / 100) ^ (p + 4), 26, by positivity, by positivity, by norm_num, ?_⟩
  intro α hα δ hδ hδ1 t r y hr hrt R₀ Rd
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  obtain ⟨hh, hh1, hK'⟩ := hslope δ hδ hδ1
  let h := m * δ ^ a
  let ε := δ * h / 100
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := by
    have : δ * h ≤ 1 := (mul_le_of_le_one_left hh.le hδ1).trans hh1
    unfold ε; linarith
  have he : ε ^ (p + 4) = (m / 100) ^ (p + 4) * δ ^ ((1 + a) * (p + 4)) := by
    have : ε = m / 100 * δ ^ (1 + a) := by
      unfold ε h; rw [Real.rpow_add hδ, Real.rpow_one]; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le]
  have hR (e : ℕ) : 26 * (r : ℝ) ≤ Rd e := by
    have h2 : (r : ℝ) ≤ 2 ^ e * r := le_mul_of_one_le_left hr0.le (one_le_pow₀ (by norm_num))
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  obtain ⟨sp, hsp⟩ := speed_choice.{v} α
  obtain ⟨F, hF, HF⟩ := G α hα ε hε hε1 t r y hr hrt
  choose T hT HT using fun e : ℕ =>
    local_box.{v} (Real.sqrt α) sp h ε y hr hrt (hR e)
  refine ⟨fun e => if e = 0 then F e ∪ T e else F e, fun e => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (hF e).union (hT e)
    · exact hF e
  intro S _ X hX box
  obtain ⟨B1, B2⟩ := HF S X hX
  have hd : X.d = Real.sqrt α := by rw [Diagram.d, hX]
  have loc := HT 0 S X hd (hsp S X hX)
  have even : X.speed (-h) = X.speed h := by
    obtain ⟨_, _, h⟩ := uniformScore.{v} 0 le_rfl
    exact ((h S X).2.2.2.2.1 _).1
  constructor
  · filter_upwards [fine_all X, B1, loc] with ω hω b1 hl
    rintro ⟨q, hq, hw, hb⟩
    have hf : Fails X h ε t r y ω := by
      by_contra hf
      have := steady_or_fails X hrt y hω hδ hh hh1 (hK' S X) even hf q hq hw
      rcases hb with hb | hb
      · exact absurd this.1 (not_le.mpr hb)
      · exact absurd this.2 (not_le.mpr hb)
    have first (g : LocalFails X h ε t r y ω) : ∃ e, ω ∈ box e :=
      ⟨0, show _ ∈ (if (0 : ℕ) = 0 then F 0 ∪ T 0 else F 0) by
        rw [ite_eq_left rfl]; exact .inr (hl.mpr g)⟩
    rcases hf with g | g | g
    · exact first (.inl g)
    · exact first (.inr g)
    · obtain ⟨e, he⟩ := b1 g
      refine ⟨e, show _ ∈ (if e = 0 then F e ∪ T e else F e) from ?_⟩
      split_ifs
      · exact .inl he
      · exact he
  · intro e
    have x0 : 0 ≤ R₀ e ^ (1 - om) := by positivity
    -- the common bound
    let E := Real.exp (-(c₀ * (m / 100) ^ (p + 4) * δ ^ ((1 + a) * (p + 4)) * R₀ e ^ (1 - om)))
    have key {c s : ℝ} (hc : c₀ ≤ c) (h2 : ε ^ (p + 4) ≤ s) {x : ℝ} (hx : R₀ e ^ (1 - om) ≤ x) :
        Real.exp (-(c * s * x)) ≤ E := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [mul_assoc c₀, ← he]
      have hs0 : 0 ≤ ε ^ (p + 4) := by positivity
      exact mul_le_mul (mul_le_mul hc h2 hs0 (hc₀.le.trans hc)) hx x0
        (mul_nonneg (hc₀.le.trans hc) (hs0.trans h2))
    have hE : 0 < E := Real.exp_pos _
    have p1 : X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites y (Rd e))
        (t - (Rd e).toNNReal) t ω ∈ F e} ≤ C₁ * E :=
      (B2 e).trans (mul_le_mul_of_nonneg_left (key (min_le_left _ _)
        (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)) le_rfl) hC₁.le)
    change X.law.real (box e) ≤ (C₁ + C₂) * E
    by_cases h0e : e = 0
    · subst h0e
      have p2 : X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites y (Rd 0))
          (t - (Rd 0).toNNReal) t ω ∈ T 0} ≤ C₂ * E := by
        have e1 : X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites y (Rd 0))
            (t - (Rd 0).toNNReal) t ω ∈ T 0} = X.law.real {ω | LocalFails X h ε t r y ω} := by
          refine measureReal_congr ?_
          filter_upwards [loc] with ω hl using hl
        rw [e1]
        refine (hab ε r _ hε hε1 hr measureReal_le_one (L S X t r y h ε hr hh hh1 hε hε1)).trans
          (mul_le_mul_of_nonneg_left ?_ hC₂.le)
        have e2 : c₂ * ε ^ (2 * (2 : ℝ)) * r / 2 = c₂ / 2 * ε ^ (2 * (2 : ℝ)) * r := by ring
        rw [e2]
        refine key (min_le_right _ _)
          (Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)) ?_
        have e3 : R₀ 0 = r := by simp [R₀]
        rw [e3]
        exact (Real.rpow_le_rpow_of_exponent_le hr (by linarith : 1 - om ≤ 1)).trans
          (Real.rpow_one _).le
      have sub : box 0 ⊆ {ω | boxInput (eClocks X) (sNoise X) (closeSites y (Rd 0))
          (t - (Rd 0).toNNReal) t ω ∈ F 0} ∪ {ω | boxInput (eClocks X) (sNoise X)
          (closeSites y (Rd 0)) (t - (Rd 0).toNNReal) t ω ∈ T 0} := by
        intro ω hω
        have : _ ∈ (if (0 : ℕ) = 0 then F 0 ∪ T 0 else F 0) := hω
        rwa [ite_eq_left rfl] at this
      refine (measureReal_mono sub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans ?_)
      linarith
    · have same : box e = {ω | boxInput (eClocks X) (sNoise X) (closeSites y (Rd e))
          (t - (Rd e).toNNReal) t ω ∈ F e} := by
        ext ω
        change _ ∈ (if e = 0 then F e ∪ T e else F e) ↔ _
        rw [ite_eq_right h0e]
        rfl
      rw [same]
      nlinarith [mul_pos hC₂ hE]

end TetrominoDeposition.Mix.LocalMotion
