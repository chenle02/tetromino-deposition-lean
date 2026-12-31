/- Le Chen. D1–D3, IV.1. Repetition and shortfall bound each pair of bins. Adapted from
Shells.GainFinal. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Costs
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Exit
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Pieces
public import TetrominoDeposition.Shells.GainFinal

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

open Interior (exit_tail)
open Free (bin)
open GainFinal (window_connected)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- The free-end shortfall in the form used here. -/
def Loss (P : Measure Ω) (f : Ω → AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ δ t₁ c : ℝ, 0 < δ ∧ S.t₀ ≤ t₁ ∧ 0 < c ∧ ∀ t, t₁ ≤ t → ∀ (a : ℝ) (y : ℤ),
    c ≤ P.real {w | ∀ q, panel a t (f w) q → |(q.start:ℝ)-y| ≤ S.W t →
      δ*S.B t ≤ cost v q}

/-- The two failure events on one fixed clock space. -/
def RepetitionAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧
    ∀ η D D' ε : ℝ, 0 < η → 0 < D → D ≤ D' → 0 < ε → ∃ s₁ : ℝ, S.t₀ ≤ s₁ ∧
      ∀ s : ℝ, s₁ ≤ s → ∀ (a z : ℝ) (A B J : Set ℤ), A.Nonempty → B.Nonempty →
        A ⊆ siteWindow z (D*S.W s) → B ⊆ siteWindow z (D*S.W s) →
        J.OrdConnected → A ⊆ J → B ⊆ J → J ⊆ siteWindow z (D'*S.W s) →
        P.real {ω | ¬ Connects v a s (C*(η*S.B s)) A B univ (f ω)} ≤
          P.real {ω | ¬ Connects v a s (η*S.B s) A B J (f ω)} ^ k + ε

/-- No pair of bins is joined at a small cost with probability above p₀. -/
theorem unlikely (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (hS : S.Physical v) (hc : Costs P f S v)
    (hR : RepetitionAt P f S (v 0)) (loss : Loss P f S (v 0)) {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ η s₁ : ℝ, 0 < η ∧ η ≤ 1 ∧ S.t₀ ≤ s₁ ∧ ∀ s, s₁ ≤ s → ∀ (a : ℝ) (y : ℤ) (j : ℕ) (i i' : ℤ),
      (P.map f).real (hit S (v 0) a s (η*S.B s) y j i i') ≤ p₀ := by
  obtain ⟨δ,t₁,c,hδ,_,hc0,hloss⟩ := loss
  obtain ⟨B₀,_,hcost⟩ := hc
  obtain ⟨F,C,k₀,hF,hC,_,hprob⟩ := hcost (1/8) (by constructor <;> norm_num)
  obtain ⟨u,hu,hu'⟩ := exit_tail hC (show (0:ℝ) < p₀/2 by positivity)
  obtain ⟨D,_,hD,hrange⟩ := stay_in_box (ε := 1/8) hS hF (by norm_num) (by norm_num) hC hu k₀
    1 1 zero_le_one
  let q₀ := min (p₀/2) (1/2)
  have hq₀ : 0 < q₀ := lt_min (by positivity) (by norm_num)
  have hq₁ : q₀ ≤ 1/2 := min_le_right _ _
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < c/4 by positivity)
    (show 1-q₀ < 1 by linarith)
  have hk' : (1-q₀)^(k+1) ≤ c/4 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ k)).trans hk.le
  obtain ⟨K,hK,hrep⟩ := hR (k+1) (Nat.le_add_left 1 k)
  let η := min 1 (δ/(2*K))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hKη : K*η < δ := by
    have h1 : K*η ≤ K*(δ/(2*K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h2 : K*(δ/(2*K)) = δ/2 := by field_simp
    linarith
  obtain ⟨s₂,hs₂,hrep⟩ := hrep η D D (c/4) hη (by linarith) le_rfl (by positivity)
  obtain ⟨s₃,hs₃⟩ := eventually_atTop.mp (hrange.and (hS.grow.eventually_ge_atTop 1))
  refine ⟨η,max (max s₂ s₃) t₁,hη,hη1,hs₂.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro s hs a y j i i'
  by_contra! hp
  have hs2 : s₂ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  obtain ⟨hran,hB1⟩ := hs₃ s (((le_max_right _ _).trans (le_max_left _ _)).trans hs)
  have hst : S.t₀ ≤ s := hs₂.trans hs2
  have hB : 0 < S.B s := by linarith
  have hW : 1 ≤ S.W s := one_le_pow₀ hB1
  let b := a+j*s
  let z : ℤ := y+i*⌈S.W s⌉
  let J := siteWindow z (D*S.W s)
  have start : ∀ x ∈ bin S s y i, |(x:ℝ)-z| ≤ 1*S.W s := by
    intro x hx
    obtain ⟨h1,h2⟩ := hx
    have h3 : x ≤ z+⌈S.W s⌉-1 := by
      have : (i+1)*⌈S.W s⌉ = i*⌈S.W s⌉+⌈S.W s⌉ := by ring
      simp only [z]; omega
    have h4 : (z:ℝ) ≤ x := by exact_mod_cast h1
    have h5 : (x:ℝ) ≤ (z:ℝ)+⌈S.W s⌉-1 := by exact_mod_cast h3
    rw [abs_of_nonneg (by linarith)]
    linarith [Int.ceil_lt_add_one (S.W s)]
  have hAJ : bin S s y i ⊆ J := fun x hx =>
    (start x hx).trans (mul_le_mul_of_nonneg_right hD (by linarith))
  let B := bin S s y i' ∩ J
  obtain ⟨E,hE⟩ := joined_read (v 0) b s (η*S.B s) (bin S s y i) B J
  have hh := hit_reads S (v 0) a s (η*S.B s) y j i i'
  have h1 : p₀/2 ≤ P.real (f ⁻¹' E) := by
    rw [measureReal_def,Measure.map_apply mf hh.1] at hp
    have h2 : P.real (f ⁻¹' hit S (v 0) a s (η*S.B s) y j i i') ≤ P.real (f ⁻¹' E) +
        P.real {w | ¬ SlabCost.Comparison S (v 0) F (1/8) C k₀ b s z u (f w)} := by
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
        (measureReal_union_le _ _)
      filter_upwards [reg] with w hw hx
      by_cases hcc : SlabCost.Comparison S (v 0) F (1/8) C k₀ b s z u (f w)
      · refine .inl ((hE.2 _ hw).mpr ?_)
        obtain ⟨p,hp1,hp2,hp3,-,hp4⟩ := (hh.2 _ hw).mp hx
        have hcst : cost (v 0) p ≤ 1*S.B s := (peak_cost (cut _ hw) hp1.1 hp4).trans
          (mul_le_mul_of_nonneg_right hη1 hB.le)
        have hconf := hran b z _ (cut _ hw) hcc p hp1.1 (by rw [hp1.2.1]; exact le_rfl)
          (by rw [hp1.2.2]; exact le_rfl) (start _ hp2) hcst
        exact ⟨p,hp1,hp2,⟨hp3,hconf _ ⟨hp1.1.2.1,hp1.1.2.2.1,le_rfl⟩⟩,hconf,hp4⟩
      · exact .inr hcc
    have h3 := (hprob s hst b z u hu).trans hu'
    have hp' : p₀ < P.real (f ⁻¹' hit S (v 0) a s (η*S.B s) y j i i') := hp
    linarith
  have hBne : B.Nonempty := by
    by_contra hne
    have h2 : P.real (f ⁻¹' E) ≤ P.real (∅ : Set Ω) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with w hw hx
      obtain ⟨p,-,-,h3,-⟩ := (hE.2 _ hw).mp hx
      exact absurd ⟨_,h3⟩ hne
    rw [measureReal_empty] at h2
    linarith
  have hAne : (bin S s y i).Nonempty := by
    have hm : 0 < ⌈S.W s⌉ := Int.ceil_pos.mpr (by linarith)
    exact ⟨z,le_rfl,by have : (i+1)*⌈S.W s⌉ = i*⌈S.W s⌉+⌈S.W s⌉ := by ring
                       simp only [z]; omega⟩
  have h2 : P.real {w | ¬ Connects (v 0) b s (η*S.B s) (bin S s y i) B J (f w)} ≤ 1-q₀ := by
    have h3 : P.real {w | ¬ Connects (v 0) b s (η*S.B s) (bin S s y i) B J (f w)} ≤
        P.real (f ⁻¹' E)ᶜ := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [reg] with w hw hx hmem
      exact hx ((hE.2 _ hw).mp hmem)
    rw [probReal_compl_eq_one_sub (mf hE.1)] at h3
    linarith [min_le_left (p₀/2) (1/2)]
  have h3 := hrep s hs2 b z (bin S s y i) B J hAne hBne hAJ inter_subset_right
    (window_connected _ _) hAJ inter_subset_right subset_rfl
  have h4 := (pow_le_pow_left₀ measureReal_nonneg h2 (k+1)).trans hk'
  have h5 : c ≤ P.real {w | ¬ Connects (v 0) b s (K*(η*S.B s)) (bin S s y i) B univ (f w)} := by
    refine (hloss s ((le_max_right _ _).trans hs) b z).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [reg] with w hw hx hj
    obtain ⟨p,hp1,hp2,-,-,hp4⟩ := hj
    have h6 := hx p hp1 (by simpa only [one_mul] using start _ hp2)
    have h7 := peak_cost (cut _ hw) hp1.1 hp4
    have h8 := mul_lt_mul_of_pos_right hKη hB
    linarith
  linarith

end TetrominoDeposition.Sh.Crossing.Confined.Gain
