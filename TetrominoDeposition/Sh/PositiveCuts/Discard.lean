/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Range
public import TetrominoDeposition.Sh.PositiveCuts.Moments
public import TetrominoDeposition.Sh.PositiveCuts.Growth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Data} {S : Scales} {C b ρ ζ c A : ℝ}

lemma discard_cover (hN : Clocks P N) (hl : Law P N d) {E : Set Ω}
    (he : ∀ ω ∈ E, d.WitnessEvent (N ω) C b)
    (hC : C*d.T ≤ d.n^(4 : ℝ)) :
    mass P N d (Discard ρ N d E) ≤
      mass P N d (univ ×ˢ Eᶜ) +
      (mass P N d ({o | o.1 ≤ d.n^(1-ρ/8)} ×ˢ univ) +
        mass P N d ({o | (d.T : ℝ)/2 ≤ o.1} ×ˢ univ)) := by
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_union_le _ _)))
  filter_upwards [hl.contributes hN] with x hx
  intro ho
  by_cases hg : x.2 ∈ E
  · have hm := (contributes_near (he _ hg) hx).trans hC
    by_cases h1 : x.1.1 ≤ d.n^(1-ρ/8)
    · exact .inr (.inl ⟨h1,mem_univ _⟩)
    by_cases h2 : (d.T : ℝ)/2 ≤ x.1.1
    · exact .inr (.inr ⟨h2,mem_univ _⟩)
    exact (ho.elim (fun h => h ⟨le_of_not_ge h1,le_of_not_ge h2,hm⟩)
      (fun h => h.elim (fun h => h hg) (fun h => h hx.2.1))).elim
  · exact .inl ⟨mem_univ _,hg⟩

lemma discard (hl : AnchorVacancyLaws.{u}) (hm : MassBound.{u} S 4 (1/4) b)
    (hr : 0 < ρ) (hz : ζ ∈ Ioo 0 (1/2)) (hc : 0 < c) (ha : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ Uniform.{u} S 4 (1/4) fun B Ω _ P N d =>
      Regime S ρ ζ d → ∀ E : Set Ω, MeasurableSet E → P.real Eᶜ ≤ A*d.n^(-c) →
        (∀ ω ∈ E, d.WitnessEvent (N ω) C b) →
        mass P N d (Discard ρ N d E) ≤ ENNReal.ofReal (B*d.n^(-δ)) := by
  obtain ⟨K,k,hK,_,h⟩ := hm.1 2 (c/4) (by norm_num) (by positivity)
  obtain ⟨U,j,hU,_,hu⟩ := hm.2.1 1 (ρ/8) 1 le_rfl (by positivity) one_pos
  obtain ⟨q,hq,hq',_⟩ := hm.2.2.2 ζ hz
  obtain ⟨V,l,hV,_,hv⟩ := hq' 1 le_rfl
  let δ := min (c/4) (min 1 q)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,K*A^(1/2 : ℝ)+(U+V),max 1 (max C (max k (max j l))),
    by positivity,le_max_left _ _,?_⟩
  intro Ω _ P _ N hN d hn ha' hr' E hE hbad hw
  simp only [max_le_iff] at hn
  obtain ⟨h1,hcn,hk,hj,hℓ⟩ := hn
  have hn' := zero_lt_one.trans_le h1
  have hT : C * d.T ≤ d.n^(4 : ℝ) := by
    rw [hr'.2.1.1]
    calc _ ≤ d.n^(1 : ℝ) * d.n^(1+ζ) := by rw [Real.rpow_one]; gcongr
         _ ≤ _ := by
           rw [← Real.rpow_add hn']
           exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hz.2])
  have hμ := law hl hN ha'
  have hcost := hμ.clock hE.compl (h Ω P N hN d hk ha').2
  have hbeg := hu Ω P N hN d hj ha' (by linarith [hr'.2.2])
  have hend := hv Ω P N hN d hℓ ha' hr'.2.1
  simp only [div_one] at hend
  refine (discard_cover hN hμ hw hT).trans ((add_le_add hcost
    (add_le_add (hμ.slice (measurableSet_le measurable_fst measurable_const) hbeg)
      (hμ.slice (measurableSet_le measurable_const measurable_fst) hend))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_mul,add_mul]
  have h₁ : δ ≤ c/4 := min_le_left _ _
  have h₂ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ ≤ q := (min_le_right _ _).trans (min_le_right _ _)
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · calc _ ≤ K * d.n^(c/4) * (A*d.n^(-c))^(1/2 : ℝ) := by gcongr
         _ ≤ _ := by rw [clock_cost hn' ha]; gcongr; linarith
  · gcongr
  · gcongr

end TetrominoDeposition.Sh.Refill
