/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmLift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

lemma carry_independence {ι E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    {f : Ω → E} {g : S → E} (hf : Measurable f) (hg : Measurable g)
    (he : IdentDistrib f g P Q) (j : ι → E → A) (hj : ∀ i, Measurable (j i))
    (hi : iIndepFun (fun i => j i ∘ f) P) : iIndepFun (fun i => j i ∘ g) Q := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map fun i => (hj i).comp hg).mpr
  have e := (he.comp (Measurable.of_eval hj)).map_eq
  change Q.map ((fun x i => j i x) ∘ g) = _
  rw [← e]
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map fun i => (hj i).comp hf).mp hi
  simp_rw [fun i => (he.comp (hj i)).map_eq] at h
  exact h

variable {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma film_marked (hc : MarkedClocks α P N M)
    (he : IdentDistrib (fun ω => (N ω,M ω)) (fun f => (frames f,flags f)) P ρ) :
    MarkedClocks α ρ frames flags := by
  have hN : IdentDistrib N frames P ρ := he.comp measurable_fst
  have hM : IdentDistrib M flags P ρ := he.comp measurable_snd
  obtain ⟨⟨mn,_,hi,hj,hl⟩,mb,hb,hu,hv⟩ := hc
  refine ⟨⟨frames_meas,Eventually.of_forall (fun f => f.property.1),
    carry_independence mn frames_meas hN (fun i f => f i) (fun _ => measurable_pi_apply _) hi,
    ?_,?_⟩,flags_meas,?_,carry_independence mb flags_meas hM (fun i f => f i)
      (fun _ => measurable_pi_apply _) hu,fun i => (hM.comp (measurable_pi_apply i)).hasLaw (hv i)⟩
  · intro i n t ht
    exact carry_independence mn frames_meas hN
      (fun j : Fin n => fun f => f i (t j.succ) - f i (t j.castSucc))
      (fun _ => by fun_prop) (hj i n t ht)
  · intro i s t hst
    have h : Measurable (fun f : Counts => f i t - f i s) :=
      by fun_prop
    exact (hN.comp h).hasLaw (hl i s t hst)
  apply (indepFun_iff_map_prod_eq_prod_map_map frames_meas.aemeasurable flags_meas.aemeasurable).mpr
  rw [← he.map_eq,← hN.map_eq,← hM.map_eq]
  exact hb.map_prod_eq_prod_map_map mn.aemeasurable mb.aemeasurable

end Chord

end TetrominoDeposition.Cell
