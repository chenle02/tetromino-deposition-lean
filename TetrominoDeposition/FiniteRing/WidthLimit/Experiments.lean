/-
Le Chen. T:width-limit. Match the ring experiments to the centered line word. The product
constructions follow Ring/VarianceProof.lean.
-/
module

public import TetrominoDeposition.FiniteRing.WidthLimitTarget
public import TetrominoDeposition.LineVariance.CenteredLaw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {L : ℕ} [NeZero L]
  {N : Ω → Counts} {B : Ω → Marks}

/-- At fixed time the two profiles use the same joint law of count and word. -/
lemma clocks_ident (h : Inputs μ P N B) (ha : Admissible L μ) (t : Time)
    {R : S → SiteCounts L} {M : S → ℕ → Mark} (hc : RingClocks Q R)
    (hm : RingMarks μ Q M) (hi : IndepFun R M Q) :
    IdentDistrib (fun ω => rankedProfile t (R ω, M ω))
      (fun ω => height (centeredStream L (N ω) (B ω)) (total (centeredClocks L (N ω)) t)) Q P := by
  -- Extend the ring clocks off the ring, then take a fresh mark array.
  have hw := clocks_added hc h.1
  have hf : MeasurePreserving Prod.fst ((Q.prod P).prod P) (Q.prod P) := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd ((Q.prod P).prod P) P := measurePreserving_snd
  have he : Inputs μ ((Q.prod P).prod P)
      ((fun ω : S × Ω => addClocks (R ω.1) (N ω.2)) ∘ Prod.fst) (B ∘ Prod.snd) :=
    ⟨pull_clocks hw hf, h.2.1.comp measurable_snd, indepFun_prod hw.1 h.2.1,
      pull_indep hs (fun _ => h.2.1.eval) h.2.2.2.1,
      fun i => (h.2.2.2.2 i).comp hs.hasLaw⟩
  -- Row zero supplies independent chronological marks with the given law.
  have row : RingMarks μ P (fun ω k => B ω (0,k)) :=
    ⟨h.2.2.2.1.precomp (g := fun k : ℕ => ((0 : ℤ),k)) (fun _ _ e => (Prod.mk.inj e).2),
      fun k => h.2.2.2.2 (0,k)⟩
  have hr : HasLaw R (Q.map R) Q := hasLaw_map hc.1.aemeasurable
  have hp := hi.hasLaw_prod hr hm.joint_law
  have hp' := IndepFun.hasLaw_prod
    (hr.comp ((measurePreserving_fst (μ := Q) (ν := P)).comp hf).hasLaw)
    (row.joint_law.comp hs.hasLaw)
    (indepFun_prod (hc.1.comp measurable_fst) (Measurable.of_eval fun k : ℕ =>
      (measurable_pi_apply ((0 : ℤ),k)).comp h.2.1))
  refine ((hp.identDistrib hp').comp (rankedProfile_meas t)).trans ?_
  obtain ⟨_,_,_,_,_,hz,hi',hk⟩ := clock_law ha he
  obtain ⟨_,hk₀,hz₀,hi₀⟩ := centeredLaw h L t
  have left := (hi'.comp (measurable_pi_apply t) measurable_id).hasLaw_prod (hk t).1
    (hz.2.1.hasLaw_infinitePi hz.2.2 hz.1.aemeasurable)
  have right := hi₀.hasLaw_prod hk₀
    (hz₀.2.1.hasLaw_infinitePi hz₀.2.2 hz₀.1.aemeasurable)
  simpa only [comp_def, sites_addClocks, rankedProfile] using
    (left.identDistrib right).comp (height_meas L)

/-- A fixed count reads precisely the corresponding prefix of the centered word. -/
lemma fixed_ident (h : Inputs μ P N B) (j : ℕ) {X : S → Fin j → ZMod L}
    {G : S → Fin j → Mark} (hr : CountRun μ Q j X G) :
    IdentDistrib (fun ω => dropProfile (X ω) (G ω))
      (fun ω => height (centeredStream L (N ω) (B ω)) j) Q P := by
  let Z := fun ω => centeredStream L (N ω) (B ω)
  have hz : IID P (letterLaw L μ) Z := (centeredLaw h L 0).2.2.1
  have hx : HasLaw (fun ω => (X ω, G ω))
      ((Measure.pi fun _ : Fin j => uniformOn (univ : Set (ZMod L))).prod
        (Measure.pi fun _ : Fin j => μ)) Q :=
    IndepFun.hasLaw_prod (iIndepFun.hasLaw_pi hr.2.1 hr.1)
      (iIndepFun.hasLaw_pi hr.2.2.1.2 hr.2.2.1.1) hr.2.2.2
  have hp : HasLaw (fun ω => ((fun k : Fin j => (Z ω k).1), (fun k : Fin j => (Z ω k).2)))
      ((Measure.pi fun _ : Fin j => uniformOn (univ : Set (ZMod L))).prod
        (Measure.pi fun _ : Fin j => μ)) P :=
    (measurePreserving_arrowProdEquivProdArrow (ZMod L) Mark (Fin j)
      (fun _ => uniformOn (univ : Set (ZMod L))) (fun _ => μ)).hasLaw.comp (hz.prefix_law j)
  have mf : Measurable fun p : (Fin j → ZMod L) × (Fin j → Mark) =>
      dropProfile p.1 p.2 := measurable_of_countable _
  simpa only [comp_def, dropProfile_height] using (hx.identDistrib hp).comp mf

end TetrominoDeposition.FiniteRing.Limit
