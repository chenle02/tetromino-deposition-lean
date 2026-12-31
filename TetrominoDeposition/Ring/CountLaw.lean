/-
Le Chen. Total counts on a finite ring. Book, Chapters 1 and 17.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import TetrominoDeposition.Cell.Regroup
public import TetrominoDeposition.CountingPath.Blocks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma sites_meas (L : ℕ) : Measurable (sites L) :=
  Measurable.of_eval fun i => measurable_pi_apply (i.val : ℤ)

lemma total_meas (L : ℕ) [NeZero L] : Measurable (total (L := L)) :=
  Measurable.of_eval fun t => Finset.measurable_fun_sum Finset.univ
    (f := fun i (x : SiteCounts L) => x i t) fun i _ => (measurable_pi_apply i).eval

lemma sites_independent (L : ℕ) [NeZero L] (h : Clocks P N) :
    iIndepFun (fun i ω => sites L (N ω) i) P := by
  refine h.2.2.1.precomp (g := fun i : ZMod L => (i.val : ℤ)) ?_
  intro i j e
  apply ZMod.val_injective L
  exact Int.ofNat_inj.mp e

/-- Truncated subtraction distributes over the sites on monotone records. -/
lemma sum_increments (L : ℕ) [NeZero L] (h : Clocks P N) {s t : Time} (hst : s ≤ t) :
    (fun ω => ∑ i : ZMod L, (sites L (N ω) i t - sites L (N ω) i s)) =ᵐ[P]
      (fun ω => total (sites L (N ω)) t - total (sites L (N ω)) s) := by
  filter_upwards [h.2.1] with ω hx
  exact Finset.sum_tsub_distrib Finset.univ (f := fun i => sites L (N ω) i t)
    (g := fun i => sites L (N ω) i s) (fun i _ => (hx i.val).2.1 hst)

variable [IsProbabilityMeasure P]

lemma poisson_sum {ι : Type} {X : ι → Ω → ℕ} {r : Time}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) (poissonMeasure r) P) (S : Finset ι) :
    HasLaw (∑ i ∈ S, X i) (poissonMeasure (∑ _ ∈ S, r)) P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, CountingPath.zero_rate]
    exact ⟨measurable_const.aemeasurable, by
      change P.map (fun _ => (0 : ℕ)) = _
      rw [Measure.map_const, measure_univ, one_smul]⟩
  | @insert i S hin ih =>
    rw [Finset.sum_insert hin, Finset.sum_insert hin]
    exact (hi.indepFun_finsetSum_of_notMem hm hin).symm.hasLaw_add_poissonMeasure (hl i) ih

lemma total_increment_law (L : ℕ) [NeZero L] (h : Clocks P N) {s t : Time} (hst : s ≤ t) :
    HasLaw (fun ω => total (sites L (N ω)) t - total (sites L (N ω)) s)
      (poissonMeasure (L * (t-s))) P := by
  let X (i : ZMod L) (ω : Ω) := sites L (N ω) i t - sites L (N ω) i s
  have hm (i) : Measurable (X i) := h.1.eval.eval.sub h.1.eval.eval
  have hi : iIndepFun X P := (sites_independent L h).comp
    (fun _ y => y t - y s) (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))
  have hl (i) : HasLaw (X i) (poissonMeasure (t-s)) P := h.2.2.2.2 i.val s t hst
  have hs := poisson_sum hm hi hl Finset.univ
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
  apply hs.congr
  filter_upwards [sum_increments L h hst] with ω he
  rw [Finset.sum_apply]
  exact he.symm

lemma total_law (L : ℕ) [NeZero L] (h : Clocks P N) (t : Time) :
    HasLaw (fun ω => total (sites L (N ω)) t) (poissonMeasure (L * t)) P := by
  have hs := total_increment_law L h (s := 0) (t := t) bot_le
  rw [tsub_zero] at hs
  apply hs.congr
  filter_upwards [h.2.1] with ω hx
  have hz : total (sites L (N ω)) 0 = 0 := Finset.sum_eq_zero fun i _ => (hx i.val).1
  rw [hz, Nat.sub_zero]

/-- First expose all site-by-interval increments. Regrouping by interval
gives independent vectors, whose coordinate sums are the total increments. -/
lemma total_steps (L : ℕ) [NeZero L] (h : Clocks P N) :
    HasIndepIncrements (fun t ω => total (sites L (N ω)) t) P := by
  intro m t ht
  let D (i : ZMod L) (k : Fin m) (ω : Ω) :=
    sites L (N ω) i (t k.succ) - sites L (N ω) i (t k.castSucc)
  let V (ω : Ω) (p : ZMod L × Fin m) := D p.1 p.2 ω
  have md (i k) : Measurable (D i k) := h.1.eval.eval.sub h.1.eval.eval
  have mv : Measurable V := Measurable.of_eval fun p => md p.1 p.2
  have hi : iIndepFun (fun p ω => V ω p) P := by
    refine iIndepFun_uncurry' (X := D) md ?_ (fun i => h.2.2.2.1 i.val m t ht)
    refine (sites_independent L h).comp (fun _ y (k : Fin m) => y (t k.succ) - y (t k.castSucc)) ?_
    exact fun _ => Measurable.of_eval fun _ =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hv : iIndepFun (fun k ω i => D i k ω) P := by
    refine Cell.regroup mv hi (K := fun _ : Fin m => ZMod L) (fun k i => (i,k)) ?_
    rintro ⟨k,i⟩ ⟨l,j⟩ (e : (i,k) = (j,l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  have hs := hv.comp (fun _ y => ∑ i : ZMod L, y i) (fun _ => measurable_of_countable _)
  refine hs.congr fun k => ?_
  exact sum_increments L h (ht (Fin.castSucc_le_succ k))

end TetrominoDeposition.Ring
