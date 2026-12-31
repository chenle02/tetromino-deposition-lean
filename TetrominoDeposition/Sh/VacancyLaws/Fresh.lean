/- Le Chen. X1b. The fresh tests in the integrand and the change of time, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Area

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory Exchange Exchange.PriceIdentity Cell
open scoped ENNReal
namespace Count
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources}

lemma extra_eq {s : ℝ} (hs : s ∈ Ioo 0 (T:ℝ)) {n : Counts} (hn : good n)
    (hq : ∀ a, ¬ring n a (T-s.toNNReal)) (i j : ℤ) :
    extra T A B i j n ((T:ℝ)-s) = if test n T A B (s,i) j then 1 else 0 := by
  have lt : s.toNNReal < T := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1.le]
    exact hs.2
  have eq : ((T:ℝ)-s).toNNReal = T-s.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2.le),NNReal.coe_sub lt.le,
      Real.coe_toNNReal _ hs.1.le]
  have hg := PriceTable.InsertChain.good_addRing (z := j) hn (tsub_pos_of_lt lt) hq
  unfold extra flag test
  rw [eq]
  simp only [indicator,(Observe.merge_reader T A B i).choose_spec.2 _ hg _ tsub_le_self,
    hs,hq,forall_const,not_false_eq_true,true_and]

lemma y_pos (n : Counts) (o : Cut) : 0 ≤ Y n T A B o := by
  unfold Y
  split_ifs <;> norm_num

lemma y_int (hN : Clocks P N) (i : ℤ) {s : ℝ} (hs : s ∈ Ioo 0 (T:ℝ)) :
    ∫⁻ ω, ENNReal.ofReal (Y (N ω) T A B (s,i)) ∂P =
      area T A B P N i i s + area T A B P N i (i+1) s := by
  have hm : Measurable (fun ω => extra T A B i i (N ω) ((T:ℝ)-s)) :=
    (extra_meas hN i i).comp (measurable_const.prodMk measurable_id)
  unfold area
  rw [← lintegral_add_left hm]
  have hq : ∀ᵐ ω ∂P, ∀ a, ¬ring (N ω) a (T-s.toNNReal) :=
    ae_all_iff.mpr fun a => quiet_at hN a _
  apply lintegral_congr_ae
  filter_upwards [search_event hN,hq] with ω hω he
  rw [extra_eq hs hω.1 he,extra_eq hs hω.1 he]
  unfold Y
  split_ifs <;> norm_num

omit [IsProbabilityMeasure P] in
lemma readY (hN : Clocks P N) (T : Time) (A B : Sources) :
    ∃ f : Cut × Ω → ℝ, Measurable f ∧ ∀ ω, good (N ω) → ∀ o : Cut,
      o.1 ∈ Ioo 0 (T:ℝ) → f (o,ω) = Y (N ω) T A B o := by
  choose g hm he using Observe.yVersion T A B
  let H : (ℝ × Ω) × ℤ → ℝ := fun z => g z.2 (N z.1.2,z.1.1,0)
  have hh : Measurable H :=
    measurable_from_prod_countable_left fun i =>
      (hm i).comp ((hN.1.comp measurable_snd).prodMk (measurable_fst.prodMk measurable_const))
  refine ⟨fun z => H ((z.1.1,z.2),z.1.2),hh.comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd),?_⟩
  exact fun ω h o ho => he o.2 (N ω) h o.1 ⟨ho.1.le,ho.2.le⟩ 0

end Count

end TetrominoDeposition.Sh.Vacancy
