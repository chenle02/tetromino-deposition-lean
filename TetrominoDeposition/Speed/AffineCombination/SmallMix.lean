/-
Le Chen. Unit A3 AffineCombination: probability and measure bridges for
`Small`. Marginal integrals over `(μ₁.prod μ₂).prod X.law` reduce to the endpoint
product measures via measure-preserving projections. `iIndepSet` of `E i`
bounds the probability of the complement of their union by `(1 - p)^m`. On each
translate success `E i`, the `inStrip` witness gives `box` bounds (via cuts at
`s = 0` and `s = T`) and a best `passage` witness, which converts through
`EndEstimate` at `l` and `r` into a lower bound on `mix` via `Piece.line`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.StripPieces
public import TetrominoDeposition.Cell.ScoreFieldLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma mp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (Measure.map f μ) := by
    rw [hmp.map_eq]
    exact hg
  have hmap := integral_map (μ := μ) hmp.measurable.aemeasurable hg' 
  rw [hmp.map_eq] at hmap
  exact hmap.symm

lemma mp_integrable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (fun x => g (f x)) μ :=
  hmp.integrable_comp_of_integrable hg

lemma mp_real_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {S : Set β} (hS : MeasurableSet S) :
    μ.real (f ⁻¹' S) = ν.real S := by
  have hm := Measure.map_apply (μ := μ) hmp.measurable hS
  rw [hmp.map_eq] at hm
  simp only [measureReal_def, ← hm]

lemma pi_l_mp {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {μ₁ μ₂ : Measure (Profile ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    MeasurePreserving (fun z : (Profile ℝ × Profile ℝ) × Ω => (z.1.1, z.2))
      ((μ₁.prod μ₂).prod X.law) (μ₁.prod X.law) := by
  have h1 : MeasurePreserving (Prod.fst : Profile ℝ × Profile ℝ → Profile ℝ)
      (μ₁.prod μ₂) μ₁ := measurePreserving_fst
  exact h1.prod (MeasurePreserving.id X.law)

lemma pi_r_mp {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {μ₁ μ₂ : Measure (Profile ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    MeasurePreserving (fun z : (Profile ℝ × Profile ℝ) × Ω => (z.1.2, z.2))
      ((μ₁.prod μ₂).prod X.law) (μ₂.prod X.law) := by
  have h1 : MeasurePreserving (fun p : Profile ℝ × Profile ℝ => p.2)
      (μ₁.prod μ₂) μ₂ := measurePreserving_snd
  exact h1.prod (MeasurePreserving.id X.law)

lemma pi_snd_mp {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {μ₁ μ₂ : Measure (Profile ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    MeasurePreserving (fun z : (Profile ℝ × Profile ℝ) × Ω => z.2)
      ((μ₁.prod μ₂).prod X.law) X.law :=
  measurePreserving_snd

lemma compl_iUnion_real_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {E : Fin m → Set Ω}
    (hind : iIndepSet E P) (hmeas : ∀ i, MeasurableSet (E i))
    {p : ℝ} (hp : ∀ i, p ≤ P.real (E i)) :
    P.real ((⋃ i, E i)ᶜ) ≤ (1 - p) ^ m := by
  have hEeq : P.real ((⋃ i, E i)ᶜ) = ∏ i : Fin m, P.real ((E i)ᶜ) := by
    have hH : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        MeasurableSet[generateFrom {E i}] ((E i)ᶜ) := by
      intro i _
      exact (measurableSet_generateFrom (Set.mem_singleton (E i))).compl
    have hi := (iIndepSet_iff E P).mp hind
    have hb := hi Finset.univ (f := fun i => (E i)ᶜ) hH
    have hset : (⋂ i ∈ (Finset.univ : Finset (Fin m)), (E i)ᶜ) = (⋃ i, E i)ᶜ := by
      ext ω
      simp
    rw [hset] at hb
    simp only [measureReal_def, hb, ENNReal.toReal_prod]
  rw [hEeq]
  calc ∏ i : Fin m, P.real ((E i)ᶜ) ≤ ∏ _i : Fin m, (1 - p) := by
        apply Finset.prod_le_prod₀
        · intro i _
          have h1 : P.real (E i) ≤ 1 := measureReal_le_one
          rw [probReal_compl_eq_one_sub (hmeas i)]
          linarith only [h1]
        · intro i _
          rw [probReal_compl_eq_one_sub (hmeas i)]
          linarith only [hp i]
    _ = (1 - p) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma hasScore_zero_T {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    (u : ℝ) {T : ℝ} (hT : 0 ≤ T) {x y k : ℤ}
    (hpass : passage (X.N ω) (marks (X.B ω)) 0 (X.physical T) x y = (↑k : WithBot ℤ)) :
    X.HasScore 0 T u x y ω (X.d * (k : ℝ) - X.drift * T + u * ((x : ℝ) - y)) := by
  have hs1 : (X.slab 0 T).val.1 = (0 : Time) := by rw [X.slab_start 0 T, physical_zero_a3]
  have hs2 : (X.slab 0 T).val.2 = X.physical T := by rw [X.slab_finish (a := (0 : ℝ)) (p := T) le_rfl hT, zero_add]
  exact ⟨k, by rw [hs1, hs2]; exact hpass, rfl⟩

lemma inStrip_end_box_reward {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    (hn : good (X.N ω)) {u θ ν T R_rad loss_real A : ℝ} {p : ℤ}
    (hT : 0 ≤ T) (hbox : |(p : ℝ)| + R_rad ≤ A * D X u T)
    (hp : inStrip X (u + θ) ν T R_rad loss_real p false ω) :
    ∃ (x y kmax : ℤ),
      passage (X.N ω) (marks (X.B ω)) 0 (X.physical T) x y = (↑kmax : WithBot ℤ) ∧
      box ν A T (D X u T) x y ∧
      (-loss_real ≤ X.d * (kmax : ℝ) - X.drift * T + (u + θ) * ((x : ℝ) - y) -
        T * X.speed (u + θ)) := by
  unfold inStrip at hp
  dsimp only at hp
  obtain ⟨cs, x, y, q, hr, hwin, hrew, hpos⟩ := hp
  obtain ⟨kmax, hkmax_eq, hw_le⟩ := optimal_of_route hn (bot_le : (0 : Time) ≤ X.physical T) hr
  have hTmem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hlaterT : Route (X.N ω) (marks (X.B ω)) (X.physical T) y
      (Ioc (X.physical T) (X.physical T)) [] y 0 := Route.stop (by simp)
  have houtT := hpos T hTmem y [] cs q 0 hlaterT hr (by simp) (by simp)
  simp only [sub_self, mul_zero, sub_zero] at houtT
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hlater0 : Route (X.N ω) (marks (X.B ω)) (X.physical 0) y
      (Ioc (X.physical 0) (X.physical T)) cs x q := by
    rw [physical_zero_a3]
    exact hr
  have hearlier0 : Route (X.N ω) (marks (X.B ω)) 0 x
      (Ioc 0 (X.physical 0)) [] x 0 := by
    rw [physical_zero_a3]
    exact Route.stop (by simp)
  have hout0 := hpos 0 h0mem x cs [] 0 q hlater0 hearlier0 (by simp) (by simp)
  simp only [sub_zero] at hout0
  have houtT' := abs_le.mp houtT
  have hout0' := abs_le.mp hout0
  have hp1 := neg_abs_le ((p : ℝ))
  have hp2 := le_abs_self ((p : ℝ))
  refine ⟨x, y, kmax, hkmax_eq, And.intro ?_ ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [houtT'.1, houtT'.2, hbox, hp1, hp2]
  · rw [abs_le]
    have hmul : T * ν = ν * T := mul_comm T ν
    rw [hmul]
    constructor <;> linarith only [hout0'.1, hout0'.2, hbox, hp1, hp2]
  · have hqR : (q : ℝ) ≤ (kmax : ℝ) := by exact_mod_cast hw_le
    have hmulq := mul_le_mul_of_nonneg_left hqR X.d_pos.le
    linarith only [hrew, hmulq]

lemma piece_speed_lin {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {l r u ν h θ : ℝ} (w : Piece X l r u ν h) (hθ : |θ| = h / 4) :
    l < r ∧ l ∈ Icc l r ∧ r ∈ Icc l r ∧ u + θ ∈ Icc l r ∧
      (r - (u + θ)) / (r - l) + ((u + θ) - l) / (r - l) = 1 ∧
      (r - (u + θ)) / (r - l) * l + ((u + θ) - l) / (r - l) * r = u + θ ∧
      (r - (u + θ)) / (r - l) * X.speed l + ((u + θ) - l) / (r - l) * X.speed r =
        X.speed (u + θ) := by
  have hrl : l < r := by linarith only [w.pos, w.left, w.right]
  have hne : r - l ≠ 0 := ne_of_gt (by linarith only [hrl] : (0 : ℝ) < r - l)
  have hθle := abs_le.mp (le_of_eq hθ)
  have hv : u + θ ∈ Icc l r := by
    constructor <;> linarith only [w.left, w.right, hθle.1, hθle.2, w.pos]
  have hl : l ∈ Icc l r := ⟨le_rfl, hrl.le⟩
  have hr : r ∈ Icc l r := ⟨hrl.le, le_rfl⟩
  have hnum1 : (r - (u + θ)) + ((u + θ) - l) = r - l := by ring
  have hw_sum : (r - (u + θ)) / (r - l) + ((u + θ) - l) / (r - l) = 1 := by
    rw [← add_div, hnum1]
    exact div_self hne
  have hw_lr : (r - (u + θ)) / (r - l) * l + ((u + θ) - l) / (r - l) * r = u + θ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring
  refine ⟨hrl, hl, hr, hv, hw_sum, hw_lr, ?_⟩
  rw [w.line l hl, w.line r hr, w.line (u + θ) hv]
  linear_combination (X.speed u - ν * u) * hw_sum + ν * hw_lr

lemma mp_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {Q : β → Prop} (hQ : ∀ᵐ y ∂ν, Q y) :
    ∀ᵐ x ∂μ, Q (f x) :=
  hmp.quasiMeasurePreserving.ae hQ

lemma mix_lower_arith {D T C Δ l r v sl sr sv Y_l Y_r R_l R_r w_l w_r : ℝ}
    (hw_sum : w_l + w_r = 1) (hw_lr : w_l * l + w_r * r = v)
    (hw_speed : w_l * sl + w_r * sr = sv)
    (hlr_l : (C + l * Δ - T * sl) / D ≤ Y_l + R_l)
    (hlr_r : (C + r * Δ - T * sr) / D ≤ Y_r + R_r)
    (hw_l0 : 0 ≤ w_l) (hw_r0 : 0 ≤ w_r) :
    (C + v * Δ - T * sv) / D - (w_l * R_l + w_r * R_r) ≤ w_l * Y_l + w_r * Y_r := by
  have hnum : w_l * (C + l * Δ - T * sl) + w_r * (C + r * Δ - T * sr) = C + v * Δ - T * sv := by
    linear_combination C * hw_sum + Δ * hw_lr - T * hw_speed
  have hstep := add_le_add
    (mul_le_mul_of_nonneg_left
      (by linarith only [hlr_l] : (C + l * Δ - T * sl) / D - R_l ≤ Y_l) hw_l0)
    (mul_le_mul_of_nonneg_left
      (by linarith only [hlr_r] : (C + r * Δ - T * sr) / D - R_r ≤ Y_r) hw_r0)
  have heq : w_l * ((C + l * Δ - T * sl) / D - R_l) + w_r * ((C + r * Δ - T * sr) / D - R_r) =
      (w_l * (C + l * Δ - T * sl) + w_r * (C + r * Δ - T * sr)) / D -
        (w_l * R_l + w_r * R_r) := by
    ring
  rw [heq, hnum] at hstep
  exact hstep

set_option maxHeartbeats 800000 in
lemma small_pointwise_lower {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {μ₁ μ₂ : Measure (Profile ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {l r u ν h θ T ε₀ R_rad A loss_real : ℝ} {E : Set Ω} {p_strip : ℤ}
    (w : Piece X l r u ν h) (hθ : |θ| = h / 4) (hT : 0 < T) (hD1 : 1 ≤ D X u T)
    (hbox : |(p_strip : ℝ)| + R_rad ≤ A * D X u T)
    (hloss : loss_real ≤ ε₀ * D X u T)
    (hEae : ∀ᵐ ω ∂X.law, ω ∈ E → inStrip X (u + θ) ν T R_rad loss_real p_strip false ω)
    (Rl Rr : Profile ℝ × Ω → ℝ)
    (hBl : ∀ᵐ z' ∂(μ₁.prod X.law), ∀ x y : ℤ, box ν A T (D X u T) x y →
      ∀ q, X.HasScore 0 T l x y z'.2 q →
        (q - T * X.speed l) / D X u T ≤ Y X l u ν T z' + Rl z')
    (hBr : ∀ᵐ z' ∂(μ₂.prod X.law), ∀ x y : ℤ, box ν A T (D X u T) x y →
      ∀ q, X.HasScore 0 T r x y z'.2 q →
        (q - T * X.speed r) / D X u T ≤ Y X r u ν T z' + Rr z') :
    ∀ᵐ z ∂((μ₁.prod μ₂).prod X.law), z.2 ∈ E →
      -(ε₀) - (((r - (u + θ)) / (r - l)) * Rl (z.1.1, z.2) +
        (((u + θ) - l) / (r - l)) * Rr (z.1.2, z.2)) ≤ mix X l r u ν θ T z := by
  have hdpos : (0 : ℝ) < D X u T := lt_of_lt_of_le one_pos hD1
  obtain ⟨hrl, hl, hr, hv, hw_sum, hw_lr, hw_speed⟩ := piece_speed_lin w hθ
  have hw_l0 : (0 : ℝ) ≤ (r - (u + θ)) / (r - l) := by
    apply div_nonneg _ (by linarith only [hrl])
    linarith only [hv.2]
  have hw_r0 : (0 : ℝ) ≤ ((u + θ) - l) / (r - l) := by
    apply div_nonneg _ (by linarith only [hrl])
    linarith only [hv.1]
  have hEae_tri := mp_ae (pi_snd_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hEae
  have hBl_tri := mp_ae (pi_l_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hBl
  have hBr_tri := mp_ae (pi_r_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂)) hBr
  have hgood_tri := mp_ae (pi_snd_mp (X := X) (μ₁ := μ₁) (μ₂ := μ₂))
    (search_event X.clocks.1)
  filter_upwards [hEae_tri, hBl_tri, hBr_tri, hgood_tri] with z hEz hzl hzr hgz
  intro hzE
  have hgood : good (X.N z.2) := hgz.1
  have hstrip : inStrip X (u + θ) ν T R_rad loss_real p_strip false z.2 := hEz hzE
  obtain ⟨x, y, kmax, hpass, hbox_xy, hrc⟩ :=
    inStrip_end_box_reward hgood hT.le hbox hstrip
  have hs_l := hasScore_zero_T l hT.le hpass
  have hs_r := hasScore_zero_T r hT.le hpass
  have hb_l := hzl x y hbox_xy _ hs_l
  have hb_r := hzr x y hbox_xy _ hs_r
  have hdiv : (-ε₀) ≤ (-loss_real) / D X u T := by
    apply (le_div_iff₀ hdpos).mpr
    nlinarith only [hloss, hdpos.le]
  have hcomb := mix_lower_arith (D := D X u T) (T := T)
    (C := X.d * (kmax : ℝ) - X.drift * T) (Δ := (x : ℝ) - (y : ℝ)) (v := u + θ)
    (w_l := (r - (u + θ)) / (r - l)) (w_r := ((u + θ) - l) / (r - l))
    hw_sum hw_lr hw_speed hb_l hb_r hw_l0 hw_r0
  have hrc_div : (-loss_real) / D X u T ≤
      (X.d * (kmax : ℝ) - X.drift * T + (u + θ) * ((x : ℝ) - y) -
        T * X.speed (u + θ)) / D X u T := by
    apply (div_le_div_iff_of_pos_right hdpos).mpr
    exact hrc
  have hcomb' : (X.d * (kmax : ℝ) - X.drift * T + (u + θ) * ((x : ℝ) - y) -
        T * X.speed (u + θ)) / D X u T -
      (((r - (u + θ)) / (r - l)) * Rl (z.1.1, z.2) +
        (((u + θ) - l) / (r - l)) * Rr (z.1.2, z.2)) ≤ mix X l r u ν θ T z := hcomb
  linarith only [hdiv, hrc_div, hcomb']

end A3
end Rays
end TetrominoDeposition.Speed
