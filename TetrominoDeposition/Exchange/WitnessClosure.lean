/-
Le Chen. X04 proved: the gradients at every cut, the price cap and the paths at the cuts of
positive weight. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WitnessGradients
public import TetrominoDeposition.Exchange.WitnessPaths

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample
open Graphical (Counts good Time)

/-- Almost every cut is not an integer. -/
lemma floor_ae (α N : ℝ) : ∀ᵐ o ∂cuts α N, (⌊o.1⌋:ℝ) < o.1 := by
  have hc : (range fun z : ℤ => (z:ℝ)).Countable := countable_range _
  have h1 : ∀ᵐ t ∂(ENNReal.ofReal α • volume.restrict (Ioo 0 N) : Measure ℝ),
      (⌊t⌋:ℝ) < t := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_of_ae (hc.ae_notMem volume)] with t ht
    exact (Int.floor_le t).lt_of_ne fun e => ht ⟨_,e⟩
  exact Measure.quasiMeasurePreserving_fst.ae h1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts} {B : Ω → Cell.Bits}
  {α ζ g : ℝ} {W : ℕ → ℝ} {G : Set Ω}

/-- The sites reached stay below a multiple of the horizon. -/
lemma sizes_rare (hζ : 0 < ζ) (hT : (priceFamily N B α W ζ g G).SizeTails P) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℝ, ∃ K : ℝ, 0 < K ∧
      (priceFamily N B α W ζ g G).Uniformly fun n s =>
        P {ω | C*(n:ℝ)^(1+ζ) < s.reach ω + s.steps ω} ≤ ENNReal.ofReal (K*(n:ℝ)^(-J)) := by
  obtain ⟨c,C,hc,hC,h⟩ := hT
  refine ⟨C+1,by linarith,fun J => ⟨C,hC,?_⟩⟩
  have h2 : ∀ᶠ n : ℕ in atTop, Real.exp (-c*(n:ℝ)) ≤ (n:ℝ)^(-J) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_exp_neg_mul_rpow_atTop hc (-J)).bound one_pos)] with n hn
    rwa [one_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by positivity)] at hn
  filter_upwards [h,h2,eventually_ge_atTop 1] with n h3 h4 hn1 l hl
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have h5 : (n:ℝ) ≤ (n:ℝ)^(1+ζ) := by
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h6 := h3 l hl ((n:ℝ)^(1+ζ)) (by positivity)
  refine (measure_mono fun ω hω => ?_).trans (h6.trans (ENNReal.ofReal_le_ofReal ?_))
  · change (C+1)*(n:ℝ)^(1+ζ) < _ at hω
    change C*(n:ℝ)^(1+ζ)+(n:ℝ)^(1+ζ) < _
    linarith
  · refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr ?_) h4) hC.le
    nlinarith

/-- P:tt-witness for one configuration off the rare events. -/
lemma paths_ae (hG : GoodSet P N B ζ G) {ω : Ω} (hω : ω ∈ G) {n : ℕ} {l : Ordered.Offers}
    {C R : ℝ} (hR : 0 ≤ R) (hgr : GradientsAt (N ω) (B ω) ((n:ℝ)^(1+ζ)) C R)
    (hs : ((priceFamily N B α W ζ g G).sample n l).reach ω +
      ((priceFamily N B α W ζ g G).sample n l).steps ω ≤ C*(n:ℝ)^(1+ζ)) :
    ∀ᵐ o ∂(priceFamily N B α W ζ g G).ν n,
      0 < ((priceFamily N B α W ζ g G).sample n l).weight o ω →
        ((priceFamily N B α W ζ g G).sample n l).price o ω ≤ 16*(4+R)^2 ∧
        ((priceFamily N B α W ζ g G).sample n l).meeting o ω ≤ 2 ∧
        PathsAt (N ω) (B ω) ((n:ℝ)^(1+ζ)) l o (5*R+5) ∧
        (∀ L, 5*R+5 ≤ L → ((priceFamily N B α W ζ g G).sample n l).capped L o ω =
          ((priceFamily N B α W ζ g G).sample n l).price o ω) ∧
        ∀ D, 5*R+5 ≤ Real.log (2+(n:ℝ)^(1+ζ))^D →
          ((⌊o.1⌋,o.2),ω) ∈ ((priceFamily N B α W ζ g G).sample n l).counted D := by
  have hn := hG.2.2.1 ω hω
  have hN : ((((n:ℝ)^(1+ζ)).toNNReal:Time):ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by positivity)
  have hst : 0 ≤ stepsVal (N ω) (B ω) ((n:ℝ)^(1+ζ)).toNNReal ((n:ℝ)^(1+ζ)) l := by
    have h : 0 ≤ stepsVal (N ω) (B ω) ((n:ℝ)^(1+ζ)).toNNReal
      ((((n:ℝ)^(1+ζ)).toNNReal:Time):ℝ) l := steps_nonneg
    rwa [hN] at h
  simp only [priceFamily,ite_eq_left hω] at hs
  filter_upwards [cut_ae hn α ((n:ℝ)^(1+ζ)),floor_ae α ((n:ℝ)^(1+ζ))] with o ho hf
  obtain ⟨h0,h1,h2⟩ := ho
  simp only [priceFamily,Sample.weight,ite_eq_left hω]
  intro h
  obtain ⟨p1,p2,p3⟩ := cut_paths hn h0 h1 h2 hR hgr (by linarith) h
  exact ⟨p1,meeting_le,p2,p3,fun D hD =>
    ⟨hω,counted_of_paths p2 h0 h1 hf hD ((by linarith : (1:ℝ) ≤ 5*R+5).trans hD)⟩⟩

/-- The logarithmic slack is below the slack of the counted cuts. -/
lemma slack_counted {β D : ℝ} (hβ : 0 < β) (hD : β+1 ≤ D) (hζ : 0 < ζ) : ∀ᶠ n : ℕ in atTop,
    5*Real.log (2+n)^β+5 ≤ Real.log (2+(n:ℝ)^(1+ζ))^D := by
  filter_upwards [ell_tendsto.eventually_ge_atTop 10,eventually_ge_atTop 1] with n h1 hn1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have h5 : (n:ℝ) ≤ (n:ℝ)^(1+ζ) := by
    conv_lhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h2 : ell n ≤ Real.log (2+(n:ℝ)^(1+ζ)) := Real.log_le_log (by linarith) (by linarith)
  have h0 : 0 < ell n := by linarith
  have h3 : 1 ≤ ell n^β := Real.one_le_rpow (by linarith) hβ.le
  change 5*ell n^β+5 ≤ _
  calc 5*ell n^β+5 ≤ ell n^β*ell n := by nlinarith
    _ = ell n^(β+1) := by rw [Real.rpow_add h0,Real.rpow_one]
    _ ≤ ell n^D := Real.rpow_le_rpow_of_exponent_le (by linarith) hD
    _ ≤ _ := Real.rpow_le_rpow h0.le h2 (by linarith)

end TetrominoDeposition.Exchange.Weights

namespace TetrominoDeposition.Exchange

open Shells

universe u

open Weights

/-- X04 from the ordinary intervals (H09). -/
theorem witnessSupply : WitnessSupply.{u} := by
  intro α hα Ω _ P _ N B hcl h f v S hS hO
  obtain ⟨β,hβ,hgr⟩ := gradients hα hcl hS hO
  refine ⟨β,hβ,fun ζ g η G hζ hζ' _ _ _ _ _ hG => ⟨hgr ζ G hζ hζ' hG,price_cap hG,fun hT => ?_⟩⟩
  obtain ⟨C,hC,hsz⟩ := sizes_rare hζ hT
  -- one rare event serves both statements
  have main (J : ℝ) (hJ : 0 < J) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers,
      l.allowed n (S.W n) g → ∀ Q : Set Ω, (∀ ω ∈ G,
        GradientsAt (N ω) (B ω) ((n:ℝ)^(1+ζ)) C (Real.log (2+n)^β) →
        ((priceFamily N B α (fun n => S.W n) ζ g G).sample n l).reach ω +
          ((priceFamily N B α (fun n => S.W n) ζ g G).sample n l).steps ω ≤
            C*(n:ℝ)^(1+ζ) → ω ∉ Q) → P Q ≤ ENNReal.ofReal (K*(n:ℝ)^(-J)) := by
    obtain ⟨K₁,hK₁,e₁⟩ := hgr ζ G hζ hζ' hG C J hC hJ
    obtain ⟨K₂,hK₂,e₂⟩ := hsz J
    refine ⟨K₁+K₂,by positivity,?_⟩
    filter_upwards [e₁,e₂] with n h1 h2 l hl Q hQ
    have hG0 : P Gᶜ = 0 := hG.2.1
    have hsub : Q ⊆ Gᶜ ∪ ({ω | ¬GradientsAt (N ω) (B ω) ((n:ℝ)^(1+ζ)) C (Real.log (2+n)^β)} ∪
        {ω | C*(n:ℝ)^(1+ζ) < ((priceFamily N B α (fun n => S.W n) ζ g G).sample n l).reach ω +
          ((priceFamily N B α (fun n => S.W n) ζ g G).sample n l).steps ω}) := by
      intro ω hω
      by_contra hc
      simp only [mem_union,mem_compl_iff,mem_ofPred_eq,not_or,not_not,not_lt] at hc
      exact hQ ω hc.1 hc.2.1 hc.2.2 hω
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hG0,zero_add,add_mul]
    exact add_bound (by positivity) (by positivity) h1 (h2 l hl)
  refine ⟨⟨β+1,by linarith,fun D J hD hJ => ?_⟩,fun J hJ => ?_⟩
  · obtain ⟨K,hK,hm⟩ := main J hJ
    refine ⟨K,hK,?_⟩
    filter_upwards [hm,slack_counted hβ hD hζ,eventually_ge_atTop 1] with n h1 h2 hn1 l hl
    refine h1 l hl _ fun ω hω a1 a2 hc => hc ?_
    have hR : 0 ≤ Real.log (2+(n:ℝ))^β :=
      Real.rpow_nonneg (zero_le_one.trans (ell_ge hn1)) _
    filter_upwards [paths_ae hG hω hR a1 a2] with o ho hw
    obtain ⟨p1,p2,-,p4,p5⟩ := ho hw
    exact ⟨p1,p2,p5 D h2,p4⟩
  · obtain ⟨K,hK,hm⟩ := main J hJ
    refine ⟨K,hK,?_⟩
    filter_upwards [hm,eventually_ge_atTop 1] with n h1 hn1 l hl
    refine h1 l hl _ fun ω hω a1 a2 hc => hc ?_
    have hR : 0 ≤ Real.log (2+(n:ℝ))^β :=
      Real.rpow_nonneg (zero_le_one.trans (ell_ge hn1)) _
    filter_upwards [paths_ae hG hω hR a1 a2] with o ho hw
    exact (ho hw).2.2.1

end TetrominoDeposition.Exchange
