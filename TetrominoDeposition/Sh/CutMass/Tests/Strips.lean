/- Le Chen. B2–B4. Control simultaneous strip failures at each origin, D. -/
module

public import TetrominoDeposition.Sh.CutMass.CoverFromShells
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Tests

open Cover

variable {S : Scales} {J d₁ d₂ n : ℝ}

lemma separate {j k : ℕ} (h : j < k) (S : Scales) (ix : Index) :
    (centre S (radius k) ix).1 + radius k < (centre S (radius j) ix).1 := by
  have hu := (strip S ix (show 0 < radius k by unfold radius; positivity)).2
  have hl := (strip S ix (show 0 < radius j by unfold radius; positivity)).1
  have hr : 2*radius j ≤ radius k := by
    rw [radius,radius, mul_comm,←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  linarith [show 0 < radius j by unfold radius; positivity]

lemma strips (S : Scales) (ix : Index) (I : Finset ℕ) :
    (I : Set ℕ).Pairwise fun j k =>
      Disjoint (Icc (centre S (radius j) ix).1 ((centre S (radius j) ix).1 + radius j))
        (Icc (centre S (radius k) ix).1 ((centre S (radius k) ix).1 + radius k)) := by
  intro j _ k _ hne
  apply Set.disjoint_left.mpr
  intro u hu hv
  rcases lt_or_gt_of_ne hne with h | h
  · exact (separate h S ix).not_ge (hu.1.trans hv.2)
  · exact (separate h S ix).not_ge (hv.1.trans hu.2)

def exponent (d₁ d₂ J : ℝ) := -(4*(Real.log 2 + J / rate d₁ d₂))

/-- Use all subsets. A set of over one quarter of the levels pays the
entropy of this union and the prescribed failure power at the origin. -/
lemma entropy (hd : d₁ < d₂) (hJ : 0 < J) (hn : 1 ≤ n)
    {I : Finset ℕ} (hi : rate d₁ d₂ * Real.log n ≤ (I.card : ℝ))
    {T : Finset ℕ} (ht : I.card < 4*T.card) :
    Real.exp (exponent d₁ d₂ J) ^ T.card ≤ n^(-J) / (2:ℝ)^I.card := by
  have hr := rate_pos hd
  have hlog := Real.log_pos one_lt_two
  have hn₀ := zero_lt_one.trans_le hn
  have he : 0 < Real.log 2 + J / rate d₁ d₂ := by positivity
  have hcard : (I.card : ℝ) ≤ 4*T.card := by exact_mod_cast ht.le
  have he' := mul_le_mul_of_nonneg_right hcard he.le
  have h := mul_le_mul_of_nonneg_right hi (div_pos hJ hr).le
  rw [show rate d₁ d₂ * Real.log n * (J/rate d₁ d₂) = Real.log n * J by field_simp] at h
  have htwo : (2:ℝ)^I.card = Real.exp (I.card * Real.log 2) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [htwo,← Real.exp_natCast_mul,Real.rpow_def_of_pos hn₀,← Real.exp_sub,Real.exp_le_exp]
  unfold exponent
  linarith

lemma few {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hd : d₁ < d₂) (hJ : 0 < J) (hn : 1 ≤ n)
    {I : Finset ℕ} (hi : rate d₁ d₂ * Real.log n ≤ (I.card : ℝ))
    (G : ℕ → Set Ω)
    (h : ∀ T ⊆ I, P.real {ω | ∀ j ∈ T, ω ∉ G j} ≤
      Real.exp (exponent d₁ d₂ J) ^ T.card) :
    P.real {ω | ¬ Frequent I (fun j => ω ∈ G j)} ≤ 1 * n^(-J) := by
  let U := fun T : Finset ℕ => {ω | I.card < 4*T.card ∧ ∀ j ∈ T, ω ∉ G j}
  have hsub : {ω | ¬ Frequent I (fun j => ω ∈ G j)} ⊆ ⋃ T ∈ I.powerset, U T := by
    intro ω hω
    exact mem_iUnion.mpr ⟨I.filter fun j => ω ∉ G j,mem_iUnion.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),lt_of_not_ge hω,
        fun _ hj => (Finset.mem_filter.mp hj).2⟩⟩
  have hu (T) (ht : T ∈ I.powerset) : P.real (U T) ≤ n^(-J) / (2:ℝ)^I.card := by
    by_cases hc : I.card < 4*T.card
    · simp only [U,hc,true_and]
      exact (h T (Finset.mem_powerset.mp ht)).trans (entropy hd hJ hn hi hc)
    · simp only [U,hc,false_and,Set.ofPred_false,measureReal_empty]
      positivity
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hu).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset]
  push_cast
  exact le_of_eq (by field_simp)

end Tests

end TetrominoDeposition.Sh.Cuts.Parts
