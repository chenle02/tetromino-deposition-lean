/- The Brownian path law and independent products of weak limits for U4(b). -/
module

public import TetrominoDeposition.Goe.StationaryTarget
public import TetrominoDeposition.Goe.StationaryBTarget
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace StationaryB

variable {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {V : ℝ≥0} {B : S → ℝ → ℝ} {β : Measure C(ℝ, ℝ)} [IsProbabilityMeasure β]

def path (hb : LineBrownian Q V B) (s : S) : C(ℝ, ℝ) := ⟨B s, hb.continuous s⟩

omit [IsProbabilityMeasure Q] in
/-- As in the line law uniqueness argument, evaluate on a monotone sequence through
the given sites and zero. The limiting canonical process is pinned only a.s. -/
lemma path_law (hb : LineBrownian Q V B) (hβ : BrownianLaw V β) :
    HasLaw (path hb) β Q := by
  let ev := fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)
  have me : Measurable ev := measurable_pi_iff.mpr fun x => ContinuousMap.measurable_eval x
  have mp : Measurable (path hb) := ContinuousMap.measurable_iff_eval.mpr fun x =>
    (measurable_pi_apply x).comp hb.measurable
  have eq : Q.map B = β.map ev := by
    have : IsProbabilityMeasure (β.map ev) :=
      (Measure.isProbabilityMeasure_map_iff me.aemeasurable).mpr inferInstance
    refine IsProjectiveLimit.unique (P := fun J => (β.map ev).map J.restrict)
      (fun J => ?_) (fun _ => rfl)
    let F := insert (0 : ℝ) J
    have hF : 0 < F.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
    let t := fun i : ℕ => F.orderEmbOfFin rfl ⟨min i (F.card - 1), by omega⟩
    have ht : Monotone t := fun i j hij => (F.orderEmbOfFin rfl).monotone
      (Fin.mk_le_mk.mpr (min_le_min_right _ hij))
    have hc (x : ℝ) (hx : x ∈ F) : ∃ i, t i = x := by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin F rfl] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, congrArg _ (Fin.ext (min_eq_left (by omega)))⟩
    obtain ⟨k, hk⟩ := hc 0 (Finset.mem_insert_self _ _)
    choose m hm using fun x : J => hc x.1 (Finset.mem_insert_of_mem x.2)
    let G := fun (u : ℕ → ℝ) (x : J) =>
      ∑ i ∈ Finset.range (m x), u i - ∑ i ∈ Finset.range k, u i
    have mg : Measurable G := measurable_pi_iff.mpr fun x => by unfold G; fun_prop
    let inc := fun (f : ℝ → ℝ) (i : ℕ) => f (t (i+1)) - f (t i)
    have sum (f : ℝ → ℝ) (hf : f 0 = 0) : J.restrict f = G (inc f) := by
      funext x
      have he (i : ℕ) := Finset.sum_range_sub (fun j => f (t j)) i
      simp only [Finset.restrict, G, inc, he, hm, hk, hf]
      ring
    have hid : IdentDistrib (inc ∘ B) (inc ∘ ev) Q β :=
      IdentDistrib.pi (fun i => (hb.gaussian _ _ (ht i.le_succ)).identDistrib
        (hβ.gaussian _ _ (ht i.le_succ))) (hb.independent.nat ht) (hβ.independent.nat ht)
    change (Q.map B).map J.restrict = (β.map ev).map J.restrict
    rw [Measure.map_map (Finset.measurable_restrict J) hb.measurable,
      Measure.map_map (Finset.measurable_restrict J) me]
    refine (Measure.map_congr (Eventually.of_forall fun s => sum (B s) (hb.pinned s))).trans
      ((hid.comp mg).map_eq.trans (Measure.map_congr ?_))
    filter_upwards [hβ.pinned] with f hf using (sum (ev f) hf).symm
  refine ⟨mp.aemeasurable, ?_⟩
  have hm : ContinuousMap.measurableSpace (X := ℝ) (Y := ℝ) =
      MeasurableSpace.comap ev (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  ext U hu
  rw [hm, MeasurableSpace.measurableSet_comap] at hu
  obtain ⟨A, ha, rfl⟩ := hu
  rw [← Measure.map_apply me ha, ← Measure.map_apply me ha, Measure.map_map me mp]
  exact congrArg (fun ν : Measure (ℝ → ℝ) => ν A) eq

/-- The arbitrary Brownian input can serve as the limit of the rescaled profiles. -/
lemma along {σ : Gaussian.Law} [IsProbabilityMeasure σ] (hb : LineBrownian Q V B)
    (hβ : BrownianLaw V β) (hs : ScaledLimit σ β) {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) :
    ∃ X : ℕ → Graphical.Profile ℝ → C(ℝ, ℝ), (∀ m Y x, X m Y x = scaledPath (n m) Y x) ∧
      TendstoInDistribution X atTop (path hb) (fun _ => σ) Q := by
  obtain ⟨X, e, h⟩ := hs
  have law := path_law hb hβ
  refine ⟨fun m => X (n m), fun m => e (n m), fun m => h.forall_aemeasurable _,
    law.aemeasurable, ?_⟩
  have eq : (Q.map (path hb)).toProbabilityMeasure = (β.map id).toProbabilityMeasure := by
    apply Subtype.ext
    simpa using law.map_eq
  rw [eq]
  exact h.tendsto.comp hn

open TopologicalSpace

lemma joint {T U Ω E F : Type} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] [TopologicalSpace E] [TopologicalSpace F]
    [BorelSpace E] [BorelSpace F] [SecondCountableTopology E] [SecondCountableTopology F]
    [PseudoMetrizableSpace E] [PseudoMetrizableSpace F]
    {μ : Measure T} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]
    {P : Measure Ω} [IsProbabilityMeasure P] {I : ℕ → T → E} {L : Ω → E}
    {X : ℕ → U → F} {Z : S → F}
    (hi : TendstoInDistribution I atTop L (fun _ => μ) P)
    (hx : TendstoInDistribution X atTop Z (fun _ => ν) Q) :
    TendstoInDistribution (fun m => Prod.map (I m) (X m)) atTop (Prod.map L Z)
      (fun _ => μ.prod ν) (P.prod Q) := by
  refine ⟨fun m => (hi.forall_aemeasurable m).prodMap (hx.forall_aemeasurable m),
    hi.aemeasurable_limit.prodMap hx.aemeasurable_limit, ?_⟩
  have ht := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hi.tendsto.prodMk_nhds hx.tendsto)
  convert ht using 1
  · funext m
    apply Subtype.ext
    exact (Measure.map_prod_map_of_aemeasurable μ ν (hi.forall_aemeasurable m)
      (hx.forall_aemeasurable m)).symm
  · congr 1
    apply Subtype.ext
    exact (Measure.map_prod_map_of_aemeasurable P Q hi.aemeasurable_limit hx.aemeasurable_limit).symm

end StationaryB
end TetrominoDeposition.Goe
