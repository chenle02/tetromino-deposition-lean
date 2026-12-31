/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Condition on the old sample, then discard
auxiliary clocks on both sides. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRegularGrid

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ n e K : ℝ} {N : Ω → Counts}

lemma Most.imp {F G : ℕ → Prop} {e' : ℝ} (h : Most ρ n e F) (he : e ≤ e')
    (ht : ∀ j ∈ scales ρ n, F j → G j) : Most ρ n e' G := by
  refine ⟨h.1,le_trans ?_ (h.2.trans (mul_le_mul_of_nonneg_right he (by positivity)))⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  have ⟨hi,hg⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hi,fun hf => hg (ht j hi hf)⟩

/-- A cylinder bound needs no measurability of the property of the retained coordinate. -/
lemma project_ae {E : Set (Ω × Ω)} {R : Ω → Prop}
    (hp : (P.prod P).real Eᶜ ≤ K) (ht : ∀ᵐ x ∂P.prod P, x ∈ E → R x.2) :
    ∃ F : Set Ω, MeasurableSet F ∧ P.real Fᶜ ≤ K ∧ ∀ x ∈ F, R x := by
  let A := {x | ¬ R x}
  refine ⟨(toMeasurable P A)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,
    fun x hx => by by_contra h; exact hx (subset_toMeasurable _ A h)⟩
  have h : (P.prod P) (univ ×ˢ A) ≤ (P.prod P) Eᶜ := by
    apply measure_mono_ae
    filter_upwards [ht] with x he hx
    exact fun hi => hx.2 (he hi)
  rw [Measure.prod_prod,measure_univ,one_mul] at h
  rw [compl_compl,measureReal_def,measure_toMeasurable]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) h).trans hp

def Usually (P : Measure Ω) (R : Ω → Prop) : Prop :=
   ∃ F : Set Ω, MeasurableSet F ∧ 9/10 ≤ P.real F ∧ ∀ y ∈ F, R y

omit [IsProbabilityMeasure P] in
lemma Usually.one {R : Ω → Prop} (h : Usually P R) : ∃ y, R y := by
  obtain ⟨F,-,hf,hr⟩ := h
  have hh : F.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,measureReal_empty] at hf
    linarith
  exact ⟨_,hr _ hh.choose_spec⟩

lemma given (hc : Clocks P N) (he : 0 < e) (hD : (scales ρ n).Nonempty)
    {fail : ℕ → Set ((Ω × Ω) × (Ω × Ω))}
    (hf : ∀ j ∈ scales ρ n, MeasurableSet (fail j))
    (hp : ((P.prod P).prod (P.prod P)).real {x | e/40 * ((scales ρ n).card : ℝ) <
      (((scales ρ n).filter fun j => x ∈ fail j).card : ℝ)} ≤ K)
    {R : ℕ → Ω → Ω → Prop}
    (ht : ∀ᵐ w ∂(P.prod P).prod (P.prod P), ∀ j ∈ scales ρ n, w ∉ fail j → R j w.1.2 w.2.2) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ (1+40/e)*K ∧
      ∀ x ∈ E, good (N x) ∧ Most ρ n e fun j => Usually P (R j x) := by
  have hk := measureReal_nonneg.trans hp
  obtain ⟨G,_,hg,hr⟩ := condition he hD hf hk hp
  refine project_ae (E := G) (hg.trans (by rw [add_mul,one_mul];linarith)) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod ht,
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hc).2] with x hx hx' hG
  refine ⟨hx',(hr x hG).imp (by linarith) ?_⟩
  intro j hj h
  let F := {y | (x,y) ∈ fail j}
  have ht' : ∀ᵐ y ∂P.prod P, y ∈ Fᶜ → R j x.2 y.2 := hx.mono fun _ hy => hy _ hj
  obtain ⟨E,hm,hp',he'⟩ := project_ae (E := Fᶜ) (K := 1/10) (by rwa [compl_compl]) ht'
  rw [probReal_compl_eq_one_sub hm] at hp'
  exact ⟨E,hm,by linarith,he'⟩

end TetrominoDeposition.Sh.Upright.Refill
