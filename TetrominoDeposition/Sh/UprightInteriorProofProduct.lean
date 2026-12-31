/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Integrate first
over the second record and separate panels in the first. Adapted from Shells,
Interior.TwinSection, Interior.TwinProduct, Interior.TwinSubset.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section TwinSection

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {E : Set Cell.Copies}

def twinSection (E : Set Cell.Copies) (X : AxisZ) :=
  D.μ.real {Y | (X,Y) ∈ E}

lemma twinSection_meas (he : MeasurableSet E) : Measurable (twinSection D E) :=
  (measurable_measure_prodMk_left (ν := D.μ) he).ennreal_toReal

lemma twinSection_integral (he : MeasurableSet E) :
    (∫ X, twinSection D E X ∂D.μ) = (D.μ.prod D.μ).real E := by
  have hi : Integrable (E.indicator (1 : Cell.Copies → ℝ)) (D.μ.prod D.μ) :=
    (integrable_const _).indicator he
  rw [← integral_indicator_one he,integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hh : MeasurableSet {Y | (X,Y) ∈ E} := he.preimage measurable_prodMk_left
  have heq : (fun Y => E.indicator (1 : Cell.Copies → ℝ) (X,Y)) =
      {Y | (X,Y) ∈ E}.indicator 1 := by
    funext Y
    by_cases h : (X,Y) ∈ E <;> simp [h]
  change twinSection D E X = ∫ Y, E.indicator 1 (X,Y) ∂D.μ
  rw [heq,integral_indicator_one hh]
  rfl

lemma twinSection_local {a b : ℝ} (he : PairLocal a b E) :
    (Diameter.Region.mk a b univ).Local (twinSection D E) := by
  intro X Y hx hy hl
  rw [twinSection,twinSection,D.transport (he X hx).2.1,D.transport (he Y hy).2.1]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [D.support] with ω hω
  exact Iff.of_eq ((he _ hω.1).1.2 X Y hx hy hl)

lemma twin_indep {a t : ℝ} (ht : 0 < t) {J : Finset ℕ}
    {g : ↥J → AxisZ → ℝ} (hg : ∀ j, Measurable (g j))
    (hl : ∀ j, (Diameter.Region.mk (a+(j.val:ℝ)*t) (a+(j.val:ℝ)*t+t) univ).Local (g j)) :
    iIndepFun g D.μ := by
  let R (j : ↥J) := Diameter.Region.mk (a+(j.val:ℝ)*t) (a+(j.val:ℝ)*t+t) univ
  have hd (i j : ↥J) (h : i.val < j.val) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc,← add_one_mul,← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) ht.le)
  refine D.clocks.separate _ R (fun _ => lt_add_of_pos_right _ ht) ?_ g hg hl
  intro i j hij
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Subtype.ext h)) with h|h
  · exact Or.inl (hd _ _ h)
  · exact Or.inr (Or.inl (hd _ _ h))

end TwinSection

section TwinProduct

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {J : Finset ℕ} {a t : ℝ}
  {E : ↥J → Set Cell.Copies}

lemma twin_sections (ht : 0 < t)
    (hl : ∀ j, PairLocal (a+j.val*t) (a+j.val*t+t) (E j))
    {X : AxisZ} (hX : RegularAxis X) :
    twinSection D (⋂ j, E j) X = ∏ j, twinSection D (E j) X := by
  let s (j : ↥J) := {Y : AxisZ | (X,Y) ∈ E j}
  have h (j) : LocalSet (a+j.val*t) (a+j.val*t+t) (s j) := (hl j _ hX).2
  let g (j) := (s j).indicator (1 : AxisZ → ℝ)
  have hi : iIndepFun g D.μ := twin_indep D ht
    (fun j => measurable_const.indicator (h j).1) (fun j => (h j).indicator)
  have hu := hi.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun _ => {(1:ℝ)}) (fun _ _ => measurableSet_singleton _)
  have he (i) : g i ⁻¹' {1} = s i := by
    ext Y
    exact Set.indicator_eq_one_iff_mem ℝ
  simp only [he] at hu
  have hs : {Y : AxisZ | (X,Y) ∈ ⋂ j, E j} = ⋂ j ∈ Finset.univ, s j := by
    ext Y
    simp only [mem_ofPred_eq,mem_iInter,Finset.mem_univ,forall_const,s]
  unfold twinSection
  rw [hs,measureReal_def,hu,ENNReal.toReal_prod]
  rfl

lemma twin_product (ht : 0 < t) (hm : ∀ j, MeasurableSet (E j))
    (hl : ∀ j, PairLocal (a+j.val*t) (a+j.val*t+t) (E j)) :
    (D.μ.prod D.μ).real (⋂ j, E j) = ∏ j, (D.μ.prod D.μ).real (E j) := by
  let g j := twinSection D (E j)
  have hg (j) : Measurable (g j) := twinSection_meas D (hm j)
  have hi : iIndepFun g D.μ :=
    twin_indep D ht hg (fun j => twinSection_local D (hl j))
  have h₀ := MeasurableSet.iInter hm
  rw [← twinSection_integral D h₀]
  refine Eq.trans ?_ ((hi.integral_fun_prod_eq_prod_integral
    (fun j => (hg j).aestronglyMeasurable)).trans ?_)
  · apply integral_congr_ae
    apply (ae_map_iff D.meas.aemeasurable
      (measurableSet_eq_fun (twinSection_meas D h₀)
        (Finset.measurable_fun_prod Finset.univ (fun j _ => hg j)))).mpr
    filter_upwards [D.support] with ω hω using twin_sections D ht hl hω.1
  · exact Finset.prod_congr rfl fun j _ => twinSection_integral D (hm j)

end TwinProduct

section TwinSubset

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

def TwinTrials (a t p : ℝ) (E : ℕ → ℤ → Set Cell.Copies) : Prop :=
  ∀ j i, MeasurableSet (E j i) ∧ PairLocal (a+j*t) (a+j*t+t) (E j i) ∧
    (D.μ.prod D.μ).real (E j i) ≤ p

variable {a t r : ℝ} {E : ℕ → ℤ → Set Cell.Copies}

lemma twin_subset (ht : 0 < t) (hr : 0 < r) (hu : r ≤ 1)
    (he : TwinTrials D a t ((r/2)^2) E) (b : ℕ → ℤ) (m : ℕ)
    (J : Finset ℕ) (hj : m ≤ 2*J.card) :
    (D.μ.prod D.μ).real (⋂ j : ↥J, E j.val (b j.val)) ≤ (r/2)^m := by
  rw [twin_product D ht (fun j => (he _ _).1) (fun j => (he _ _).2.1)]
  refine (Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg) (fun i _ =>
    (he i.val (b i.val)).2.2)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul]
  exact pow_le_pow_of_le_one (by positivity) ((half_le_self hr.le).trans hu) hj

lemma twin_frequent (ht : 0 < t) (hr : 0 < r) (hu : r ≤ 1)
    (he : TwinTrials D a t ((r/2)^2) E) (b : ℕ → ℤ) (m : ℕ) :
    (D.μ.prod D.μ).real (twinFrequent E m b) ≤ r^m := by
  let S := (Finset.range m).powerset.filter (fun J => m ≤ 2*J.card)
  let F (J : Finset ℕ) := ⋂ j : ↥J, E j.val (b j.val)
  have hs : twinFrequent E m b ⊆ ⋃ J ∈ S, F J := by
    rintro Z ⟨J,hJ,hj,h⟩
    exact mem_iUnion₂.mpr ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ,hj⟩,
      mem_iInter.mpr (fun j => h _ j.property)⟩
  have hJ : (S.card : ℝ) ≤ 2^m := by
    have hm := Finset.card_le_card (show S ⊆ (Finset.range m).powerset from
      Finset.filter_subset _ _)
    rw [Finset.card_powerset,Finset.card_range] at hm
    exact_mod_cast hm
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le S F).trans
    ((Finset.sum_le_sum fun J h => twin_subset D ht hr hu he b m J
      (Finset.mem_filter.mp h).2).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (r/2)^m)).trans_eq ?_
  rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end TwinSubset

end TetrominoDeposition.Shells.Interior.BarIn
