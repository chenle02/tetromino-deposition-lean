/-
Le Chen. The edge, module 22: `UniformEdge` of `Mix.ChordTarget`, that is
L:power-edge-pair, the deficit of the mean, L:power-edge-two and Steps 1 and 2 for
T:power-upper, with every constant and every first duration before the fraction.
-/
module

public import TetrominoDeposition.Mix.Edge.Sums
public import TetrominoDeposition.Mix.Edge.Transfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell Chord Cell.Edge Mix.Edge

universe v

section Film

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ε K T r : ℝ}
  {P : Measure Film} [IsProbabilityMeasure P] {g : S → Film}
  (hcP : MarkedClocks X.α P frames flags) (hg : MeasurePreserving g X.law P)
  (htape : ∀ᵐ ω ∂X.law, tape (g ω) = (X.N ω, marks (X.B ω)))

include hcP in
lemma near_film (hn : NearEdge X ε) (u : ℝ) (hu : 0 ≤ u) :
    v0 P + X.α * u - ε * √(X.α : ℝ) * max 1 (√(X.α : ℝ) * u) ≤
      velocity P frames (marks ∘ flags) u := by
  have h := near_all X hn hu
  rw [v0_film X hcP] at h
  exact h

include hcP hg htape in
/-- A triple of the statement is a triple on the film. -/
lemma triple_film (h : EdgeTriple X ε K r T) : Triple X.α P ε K T where
  clocks := hcP
  pos := X.pos
  defect := h.1.1
  near := near_film X hcP h.1
  horizon := h.2.1
  one_le := h.2.2.1.1
  sizes := fun t h1 hT => by
    have hs := h.2.2.1.2 _ ⟨h1, hT⟩
    have ht : X.physical ((X.α : ℝ) * t) = t := by
      apply NNReal.coe_injective
      exact mul_left_cancel₀ X.pos.ne' (phys_age X (zero_le_one.trans h1))
    have := (Mix.Edge.size_iff X hcP htape hg h.2.2.1.1 h1).mp hs
    rwa [ht] at this

end Film

/-- Steps 1 and 2 for T:power-upper: K(T) is bounded by one constant for every positive
fraction and every horizon up to the inverse of the defect. -/
theorem edgeMoments : EdgeMoments.{v} := by
  obtain ⟨C, hC, h⟩ := sizes_film
  refine ⟨C, fun S _ X ε T hn hT hεT => ⟨hC, fun l hl => ?_⟩⟩
  obtain ⟨P, _, hcP, g, hg, htape⟩ := build_model X.clocks
  have E := h X.α P ε T hcP X.pos hn.1 (near_film X hcP hn) hεT
  have hl0 : 0 ≤ l := zero_le_one.trans hl.1
  exact (Mix.Edge.size_iff X hcP htape hg hC hl.1).mpr
    (E.sizes (X.physical l) (by rw [phys_age X hl0]; exact hl.1)
      (by rw [phys_age X hl0]; exact hl.2))

/-- L:power-edge-pair, last sentence. -/
theorem edgeDeficit : EdgeDeficit.{v} := by
  intro κ hκ
  obtain ⟨r₀, h₀, h⟩ := edge_mean hκ
  refine ⟨r₀, h₀, fun S _ X ε K r T hE hr => ?_⟩
  obtain ⟨P, _, hcP, g, hg, htape⟩ := build_model X.clocks
  have E := triple_film X hcP hg htape hE
  have hr0 : 0 ≤ r := by linarith [hE.2.2.2.1]
  have hd : 0 < √(X.α : ℝ) := X.d_pos
  have hm := h X.α P ε K T E (X.physical r) (by rw [phys_age X hr0]; exact hr)
    (by rw [phys_age X hr0]; exact hE.2.2.2.2)
  rw [← flat_mean_model hcP hg htape] at hm
  have hflat : Integrable (Cell.Edge.flat X.N X.B (X.physical r) 0) X.law :=
    Cell.fromZero_int (cell_inputs X.clocks) .output _ _ _
  have hv : velocity X.law X.N (marks ∘ X.B) 0 = v0 P := by rw [v0_film X hcP]; rfl
  have e : X.mean r 0 - r * X.speed 0 = √(X.α : ℝ) *
      (∫ ω, Cell.Edge.flat X.N X.B (X.physical r) 0 ω ∂X.law - X.physical r * v0 P) := by
    have e1 : ∀ ω, X.score 0 r 0 0 ω = √(X.α : ℝ) *
        (Cell.Edge.flat X.N X.B (X.physical r) 0 ω - X.physical r * v0 P) + r * X.speed 0 :=
      fun ω => by
        have := dev_eq X (X.physical r) 0 ω
        rw [phys_age X hr0, hv] at this
        linarith
    unfold Diagram.mean
    simp only [e1]
    have hi : Integrable (fun ω => √(X.α : ℝ) *
        (Cell.Edge.flat X.N X.B (X.physical r) 0 ω - X.physical r * v0 P)) X.law :=
      (hflat.sub (integrable_const _)).const_mul _
    rw [integral_add hi (integrable_const _), integral_const_mul,
      integral_sub hflat (integrable_const _)]
    simp
  have hs := scale_age X hr0 K
  rw [← hs] at hm
  have h2 := mul_le_mul_of_nonneg_left hm hd.le
  have e2 : √(X.α : ℝ) * (κ * (K * r ^ (1/16 : ℝ) / √(X.α : ℝ))) = κ * (K * r ^ (1/16 : ℝ)) := by
    field_simp
  rw [e2] at h2
  linarith

/-- L:power-edge-two, E:power-edge-small. -/
theorem edgeTwo : EdgeTwo.{v} := by
  intro κ hκ
  obtain ⟨r₀, h₀, h⟩ := small_film (κ₀ := κ ^ 2) (by positivity)
  refine ⟨r₀, h₀, fun S _ X ε K r T hE hr => ?_⟩
  obtain ⟨P, _, hcP, g, hg, htape⟩ := build_model X.clocks
  have E := triple_film X hcP hg htape hE
  have hr0 : 0 ≤ r := by linarith [hE.2.2.2.1]
  have hd : 0 < √(X.α : ℝ) := X.d_pos
  have hsm := h X.α P ε K T E (X.physical r) (by rw [phys_age X hr0]; exact hr)
    (by rw [phys_age X hr0]; exact hE.2.2.2.2)
  have hF : (fun ω => X.score 0 r 0 0 ω - r * X.speed 0) =ᵐ[X.law] fun ω => √(X.α : ℝ) *
      (Cell.Edge.flat frames flags (X.physical r) 0 (g ω) - X.physical r * v0 P) := by
    filter_upwards [score_film X hcP htape] with ω hω using hω r hr0 0
  have hi : Integrable (fun f => |Cell.Edge.flat frames flags (X.physical r) 0 f -
      X.physical r * v0 P| ^ 2) P := by
    simp only [sq_abs]; exact flat_sq_int hcP X.pos (X.physical r)
  obtain ⟨hM, hN⟩ := norm_iff X hg
    (Z := fun f => Cell.Edge.flat frames flags (X.physical r) 0 f - X.physical r * v0 P)
    hF hd ((flat_aemeas hcP _ 0).sub_const _) (p := 2) two_ne_zero hi
  have hK : 0 ≤ K := zero_le_one.trans hE.2.2.1.1
  have hN' := hN (κ * (K * r ^ (1/16 : ℝ))) (by positivity)
  refine ⟨by exact_mod_cast hM, ?_⟩
  have e2 : ((2 : ℕ) : ℝ≥0∞) = 2 := by norm_num
  rw [e2] at hN'
  refine hN'.mpr ?_
  rw [mul_div_assoc, scale_age X hr0, mul_pow]
  simpa only [sq_abs] using hsm

/-- L:power-edge-pair, E:power-edge-pair. -/
theorem edgePair : EdgePair.{v} := by
  intro η hη _
  obtain ⟨C, r₀, hC, h₀, h⟩ := edge_pair hη
  refine ⟨C, r₀, hC, h₀, fun S _ X ε K r T hE hr x hx => ?_⟩
  obtain ⟨P, _, hcP, g, hg, htape⟩ := build_model X.clocks
  have E := triple_film X hcP hg htape hE
  have hr0 : 0 ≤ r := by linarith [hE.2.2.2.1]
  have hd : 0 < √(X.α : ℝ) := X.d_pos
  obtain ⟨Bad, hB, hgood⟩ := h X.α P ε K T E (X.physical r) (by rw [phys_age X hr0]; exact hr)
    (by rw [phys_age X hr0]; exact hE.2.2.2.2) x (by rw [phys_age X hr0]; exact hx)
  have hsub : {ω | ¬ ∃ q : ℝ, X.HasScore 0 r 0 x 0 ω q ∧
      r * X.speed 0 - C * (K * r ^ (1/16 : ℝ)) ≤ q} ≤ᵐ[X.law] g ⁻¹' toMeasurable P Bad := by
    filter_upwards [htape, hg.quasiMeasurePreserving.ae (film_ready hcP)] with ω ht hf hω
    by_contra hn
    have hb : g ω ∉ Bad := fun hb => hn (subset_toMeasurable P Bad hb)
    obtain ⟨q, hq, hle⟩ := hgood (g ω) hf hb
    have h1 : frames (g ω) = X.N ω := congrArg Prod.fst ht
    have h2 : marks (flags (g ω)) = marks (X.B ω) :=
      congrArg Prod.snd ((tape_eq (g ω)).symm.trans ht)
    rw [h1, h2] at hq
    refine hω ⟨X.d * q - X.drift * r + 0 * ((x:ℝ) - (0:ℤ)), ⟨q, ?_, rfl⟩, ?_⟩
    · rw [ScoreSupply.window]; exact hq
    have hs := scale_age X hr0 K
    rw [← hs] at hle
    have h3 := mul_le_mul_of_nonneg_left hle hd.le
    have e2 : √(X.α : ℝ) * (C * (K * r ^ (1/16 : ℝ) / √(X.α : ℝ))) =
        C * (K * r ^ (1/16 : ℝ)) := by field_simp
    have e3 : r * X.speed 0 = √(X.α : ℝ) * (X.physical r * v0 P) - X.drift * r := by
      have hv : velocity X.law X.N (marks ∘ X.B) 0 = v0 P := by rw [v0_film X hcP]; rfl
      have hq2 : √(X.α : ℝ) * √(X.α : ℝ) = X.α := Real.mul_self_sqrt X.pos.le
      have ha := phys_age X hr0
      simp only [Diagram.speed, zero_div, hv]
      rw [show X.d = √(X.α : ℝ) from rfl]
      have : r * (v0 P / √(X.α : ℝ)) = √(X.α : ℝ) * (X.physical r * v0 P) := by
        rw [mul_div_assoc', div_eq_iff hd.ne']
        linear_combination -(v0 P) * ha - (X.physical r * v0 P) * hq2
      linarith
    have e4 : X.d = √(X.α : ℝ) := rfl
    rw [e3, e4]
    linarith
  have hm : X.law {ω | ¬ ∃ q : ℝ, X.HasScore 0 r 0 x 0 ω q ∧
      r * X.speed 0 - C * (K * r ^ (1/16 : ℝ)) ≤ q} ≤ ENNReal.ofReal η := by
    refine (measure_mono_ae hsub).trans ?_
    rw [hg.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      measure_toMeasurable]
    exact hB
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hη.le hm

/-- **Unit F3, second statement.** -/
theorem uniformEdge : UniformEdge.{v} := ⟨edgePair, edgeDeficit, edgeTwo, edgeMoments⟩

end TetrominoDeposition.Mix
