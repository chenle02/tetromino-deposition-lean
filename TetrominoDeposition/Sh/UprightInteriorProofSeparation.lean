/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Average
small-interval hits over translations. Apply the cover to the independent copy. Adapted from
Shells, Interior.SepProduct, Interior.SepShift, Interior.SepCount, Interior.SepSingle,
Interior.SepSection, Interior.SepHits, Interior.Separation.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofCover
public import TetrominoDeposition.Sh.UprightInteriorProofShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section SepProduct

open Cell (Copies)
open MeasureTheory

lemma sep_product {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    {A : Set Copies} {E : Set AxisZ} {b : ℝ} (ha : MeasurableSet A) (he : MeasurableSet E)
    (hb : 0 ≤ b) (hs : ∀ X, RegularAxis X → X ∉ E → D.μ.real {Y | (X,Y) ∈ A} ≤ b) :
    (D.μ.prod D.μ).real A ≤ D.μ.real E + b := by
  let F := {X | b < D.μ.real {Y | (X,Y) ∈ A}}
  have hf : MeasurableSet F :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_left ha).ennreal_toReal
  have hm : D.μ.real F ≤ D.μ.real E := by
    rw [D.transport hf,D.transport he]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hx hω
    exact by_contra fun h => (not_lt.mpr (hs _ hx.1 h)) hω
  have hc : (D.μ.prod D.μ).real (A ∩ (Fᶜ ×ˢ univ)) ≤ b := by
    refine joint_product (ha.inter (hf.compl.prod MeasurableSet.univ)) hb ?_ _
    intro X
    by_cases hh : X ∈ F
    · simpa [hh] using hb
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (not_lt.mp hh)
    exact fun _ h => h.1
  have hu : (D.μ.prod D.μ).real (F ×ˢ univ) ≤ D.μ.real E := by
    rwa [measureReal_prod_prod,probReal_univ,mul_one]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hu hc))
  exact fun z hz => (em (z.1 ∈ F)).elim (fun h => .inl ⟨h,trivial⟩)
    (fun h => .inr ⟨hz,h,trivial⟩)

end SepProduct

section SepShift

variable {a t y w d W : ℝ} {X : AxisZ} {j z : ℤ}

lemma sep_shift (hj : |(j : ℝ)| ≤ W)
    (h : z ∈ Mid a t y w d (shiftAxis j X)) :
    z+j ∈ Mid a t y (w+W) d X := by
  obtain ⟨p,⟨hi,he,hp⟩,hz⟩ := h
  have hm := shift_contender (-j) hp
  rw [shift_inverse] at hm
  refine ⟨shiftPath (-j) p,⟨sep_widen hj hi,?_,?_⟩,?_⟩
  · rw [shift_finish]
    exact sep_widen hj he
  · rw [shift_finish]
    exact hm
  · rw [shift_site,hz,sub_neg_eq_add]

def sepHit (a t y w d h : ℝ) (z : ℤ) (X : AxisZ) : Prop :=
  ∃ i ∈ Mid a t y w d X, |(i : ℝ)-z| ≤ 2*h

lemma sep_hit_reads (a t y w d h : ℝ) (z : ℤ) :
    ∃ A, Reads (sepHit a t y w d h z) A := by
  choose E hE _ using mid_reads a t y w d
  let A : Set AxisZ := {X | ∃ i : ℤ, X ∈ E i ∧ |(i:ℝ)-z| ≤ 2*h}
  refine ⟨A, Graphical.test_exists (fun i => (hE i).1.inter (Graphical.test_const _)),?_⟩
  intro X hX
  simp only [A,sepHit,mem_ofPred_eq,fun i => (hE i).2 X hX]

end SepShift

section SepCount

lemma sep_count {M : ℕ} {a t y w d W h : ℝ} {X : AxisZ} (hh : 1 ≤ h)
    (hc : Covered M h (Mid a t y (w+W) d X)) (z : ℤ) (I : Finset ℤ)
    (hi : I ⊆ Diameter.grid W) (he : ∀ j ∈ I, sepHit a t y w d h z (shiftAxis j X)) :
    (I.card : ℝ) ≤ M*(9*h) := by
  obtain ⟨L,hL⟩ := hc
  let A (q : Fin M) := (Diameter.grid (3*h)).image (fun u => u+L q-z)
  have hs : I ⊆ Finset.univ.biUnion A := by
    intro j hj
    obtain ⟨i,hi',hn⟩ := he j hj
    obtain ⟨q,hl,hr⟩ := hL _ (sep_shift (grid_mem.mp (hi hj)) hi')
    refine Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨j+z-L q,grid_mem.mpr ?_,by omega⟩⟩
    rw [Int.cast_add] at hl hr
    obtain ⟨hnl,hnr⟩ := abs_le.mp hn
    rw [Int.cast_sub,Int.cast_add,abs_le]
    constructor <;> linarith
  have hb : I.card ≤ M*(Diameter.grid (3*h)).card := by
    refine (Finset.card_le_card hs).trans ((Finset.card_biUnion_le).trans ?_)
    exact (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul])
  have hu : ((Diameter.grid (3*h)).card : ℝ) ≤ 9*h := by
    linarith only [grid_card (show 1 ≤ 3*h by linarith)]
  exact (Nat.cast_le.mpr hb).trans (by rw [Nat.cast_mul]; gcongr)

end SepCount

section SepSingle

open MeasureTheory Filter
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma sep_single (hs : SpatialLaw D.μ) {M : ℕ} {a t y w d W h : ℝ}
    {E A : Set AxisZ} {z : ℤ} (hW : 0 < W) (hh : 1 ≤ h*W)
    (he : Reads (fun X => ¬ Covered M (h*W) (Mid a t y (w+W) d X)) E)
    (ha : Reads (sepHit a t y w d (h*W) z) A) :
    D.μ.real A ≤ M*(9*h) + D.μ.real E := by
  let I := Diameter.grid W
  let Y (j : ℤ) := shiftAxis j ⁻¹' A
  have hY (j : ℤ) : MeasurableSet (Y j) := (hs j).measurable ha.1
  have heq (j : ℤ) : D.μ.real (Y j) = D.μ.real A :=
    congrArg ENNReal.toReal ((hs j).measure_preimage ha.1.nullMeasurableSet)
  obtain ⟨hi,hv⟩ := D.tally_expect I Y (fun j _ => hY j)
  have hall (ω : Ω) : tallyCount I Y (D.read ω) ≤ (I.card : ℝ) := by
    rw [tallyCount_eq]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
  have hc : ∀ᵐ ω ∂D.law, D.read ω ∉ E → tallyCount I Y (D.read ω) ≤ M*(9*(h*W)) := by
    filter_upwards [D.support] with ω hω hout
    have hcov := not_not.mp (mt (he.2 _ hω.1).mpr hout)
    rw [tallyCount_eq]
    refine sep_count hh hcov z _ (Finset.filter_subset _ _) ?_
    exact fun j hj => (ha.2 _ (shift_regular hω.1 j)).mp (Finset.mem_filter.mp hj).2
  have hpos := zero_lt_one.trans_le hh
  have hu := tally_cap univ {ω | D.read ω ∈ E} (by positivity) (Nat.cast_nonneg _) hi hall hc
  rw [setIntegral_univ,probReal_univ,mul_one,hv,← D.transport he.1] at hu
  simp only [heq,Finset.sum_const,nsmul_eq_mul] at hu
  have hw : W ≤ (I.card : ℝ) := sep_grid_lower hW
  have hp : 0 < h := pos_of_mul_pos_left hpos hW.le
  apply le_of_mul_le_mul_left _ (hW.trans_le hw)
  linarith only [hu,mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (M:ℝ)*(9*h) by positivity)]

end SepSingle

section SepSection

open Cell (Copies)
open MeasureTheory

lemma sep_section {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    {M : ℕ} {a t y w d h c : ℝ} {X : AxisZ} {A : Set Copies}
    (ha : ReadsPair (fun z => Near h (Mid a t y w d z.1) (Mid a t y w d z.2)) A)
    (hs : ∀ z E, Reads (sepHit a t y w d h z) E → D.μ.real E ≤ c)
    (hx : RegularAxis X) (hc : Covered M h (Mid a t y w d X)) :
    D.μ.real {Y | (X,Y) ∈ A} ≤ M*c := by
  obtain ⟨L,hL⟩ := hc
  choose E he using fun i => sep_hit_reads a t y w d h (L i)
  have ht : D.μ.real (⋃ i, E i) ≤ M*c := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun i _ => hs _ _ (he i)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine le_trans ?_ ht
  have hm : MeasurableSet {Y | (X,Y) ∈ A} := ha.1.preimage measurable_prodMk_left
  rw [D.transport hm,
    D.transport (MeasurableSet.iUnion fun i => (he i).1)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hy h
  obtain ⟨i,hi,j,hj,hd⟩ := (ha.2 (X,D.read ω) hx hy.1).mp h
  obtain ⟨q,hl,hr⟩ := hL i hi
  refine mem_iUnion.mpr ⟨q,(he q).2 _ hy.1 |>.mpr ⟨j,hj,?_⟩⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith only [hl,hr,h₁,h₂]

end SepSection

section SepHits

lemma sep_hits {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    (hs : SpatialLaw D.μ) (hc : Cover D.μ D.S) {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ h b₀ : ℝ, 0 < h ∧ 0 < b₀ ∧
      ∀ᶠ t : ℝ in atTop, ∀ b ∈ Ioc (0:ℝ) b₀, ∀ a : ℝ, ∀ y z : ℤ, ∀ A,
        Reads (sepHit a t y (K*D.W t) (b*D.B t) (h*D.W t) z) A → D.μ.real A ≤ δ := by
  obtain ⟨M,hM⟩ := hc (K+1) (by linarith) _ (half_pos hδ)
  obtain ⟨u,hu,hbound⟩ := sep_small M (half_pos hδ)
  have hh : 0 < u/9 := by positivity
  obtain ⟨b₀,hb,h⟩ := hM (u/9) hh
  refine ⟨u/9,b₀,hh,hb,?_⟩
  filter_upwards [h,sep_width D.physical hh,eventually_gt_atTop 0]
    with t ht hw ht₀ b hb' a y z A ha
  obtain ⟨E,he,hμ⟩ := ht b hb' a y
  rw [add_mul,one_mul] at he
  refine (sep_single D hs (power_width_pos D.physical ht₀) hw he ha).trans ?_
  linarith only [hμ,hbound]

end SepHits

section Separation

open MeasureTheory Filter

lemma separation {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
    (hs : SpatialLaw D.μ) (hc : Cover D.μ D.S) : Separation D.μ D.S := by
  intro K hK δ hδ
  obtain ⟨M,hM⟩ := hc K hK _ (half_pos hδ)
  obtain ⟨η,hη,he⟩ := sep_small M (half_pos hδ)
  obtain ⟨h,b₀,hh,hb₀,h₂⟩ := sep_hits D hs hc hK hη
  obtain ⟨b₁,hb₁,h₁⟩ := hM h hh
  let b := min b₀ b₁
  have hb : 0 < b := lt_min hb₀ hb₁
  refine ⟨h,b,hh,hb,?_⟩
  filter_upwards [h₁,h₂] with t ht₁ ht₂ a y
  obtain ⟨E,hE,hu⟩ := ht₁ b ⟨hb,min_le_right _ _⟩ a y
  obtain ⟨A,hA,_⟩ := near_reads a t y (K*D.W t) (b*D.B t) (h*D.W t)
  refine ⟨A,hA,le_trans (sep_product D hA.1 hE.1
    (mul_nonneg (Nat.cast_nonneg M) hη.le) ?_) ((add_le_add hu he).trans_eq (add_halves δ))⟩
  intro X hX hx
  have hv := not_not.mp (mt (hE.2 _ hX).mpr hx)
  exact sep_section D hA (ht₂ b ⟨hb,min_le_left _ _⟩ a y) hX hv

end Separation

end TetrominoDeposition.Shells.Interior.BarIn
