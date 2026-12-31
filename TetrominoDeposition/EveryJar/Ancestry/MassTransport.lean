/-
Le Chen. T:line-variance (c), E:jar-mass. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.Translate
public import TetrominoDeposition.Cell.SpatialLaw

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Ancestry

open Graphical

/-- Project the measurable singleton tests, keeping the common set of good counts. -/
lemma fixed_reader (hr : JarParentReaders) (t : Time) (e : Bool) :
    ∃ A : Counts × Marks → ℤ → ℤ, Measurable A ∧
      ∀ n, good n → ∀ b, A (n,b) = jarAncestor n b e t := by
  obtain ⟨R, hm, he⟩ := hr t e
  have hR : Measurable fun z => (R z).2 := by
    apply measurable_to_countable'
    intro i
    change MeasurableSet {z | (R z).2 = i}
    rw [show {z | (R z).2 = i} = ⋃ l, {z | R z = (l,i)} by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨(R z).1, by rw [← h]⟩,
        fun ⟨_, h⟩ => congrArg Prod.snd h⟩]
    exact MeasurableSet.iUnion fun l => hm (l,i)
  refine ⟨fun p y => (R (p,t,y)).2, ?_, ?_⟩
  · exact Measurable.of_eval fun y => hR.comp (measurable_id.prodMk measurable_const)
  · intro n hn b
    funext y
    exact congrArg Prod.snd (he n hn b t le_rfl y)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {A : Counts × Marks → ℤ → ℤ} {t : Time} {e : Bool}

/-- All shifts of a good sample are good. No transfer of a nonmeasurable
set by equality in law is needed. -/
lemma moved_reader (h : Inputs μ P N B) (hp : JarParentPaths)
    (ha : ∀ n, good n → ∀ b, A (n,b) = jarAncestor n b e t) :
    ∀ᵐ ω ∂P, ∀ d y : ℤ,
      A (jarMove d (N ω,B ω)) y = jarAncestor (N ω) (B ω) e t (y+d) - d := by
  filter_upwards [(depth_and_good h.1).2] with ω hn
  intro d y
  rw [jarMove, ha _ (shifted_good hn d)]
  exact (((hp _ hn (B ω)).2 t).1 e).2.1 d y

/-- At i we see a contribution precisely if the shifted ancestor is −i.
Translate each term before summing, allowing infinite nonnegative fields. -/
lemma transport (h : Inputs μ P N B) (hm : Measurable A)
    (ha : ∀ n, good n → ∀ b, A (n,b) = jarAncestor n b e t)
    (hd : ∀ᵐ ω ∂P, ∀ d y : ℤ,
      A (jarMove d (N ω,B ω)) y = jarAncestor (N ω) (B ω) e t (y+d) - d)
    (U : Counts × Marks → ℝ≥0∞) (hu : Measurable U) :
    let X := fun ω => (N ω, B ω)
    let Z := fun ω => jarAncestor (N ω) (B ω) e t
    let total := ∫⁻ ω, jarIncoming e t U (X ω) ∂P
    let received := fun i : ℤ =>
      ∫⁻ ω, {v | Z v i = 0}.indicator (fun v => U (jarMove i (X v))) ω ∂P
    let sent := fun i : ℤ =>
      ∫⁻ ω, {v | Z v 0 = -i}.indicator (fun v => U (X v)) ω ∂P
    AEMeasurable (jarIncoming e t U ∘ X) P ∧
    total = (∑' i, received i) ∧ (∀ i, received i = sent i) ∧
    (∑' i, sent i) = ∫⁻ ω, U (X ω) ∂P := by
  intro X Z total received sent
  let F := fun i : ℤ => {p | A p 0 = -i}.indicator U
  let G := fun i : ℤ => {v | Z v i = 0}.indicator (fun v => U (jarMove i (X v)))
  let H := fun i : ℤ => {v | Z v 0 = -i}.indicator (fun v => U (X v))
  have hF (i : ℤ) : Measurable (F i) :=
    hu.indicator (measurableSet_eq_fun hm.eval measurable_const)
  have hLaw (i : ℤ) : IdentDistrib (F i ∘ jarMove i ∘ X) (F i ∘ X) P P :=
    (Cell.catalogue_input_shift h i).comp (hF i)
  have hG (i : ℤ) : F i ∘ jarMove i ∘ X =ᵐ[P] G i := by
    filter_upwards [hd] with ω hw
    have he : jarAncestor (N ω) (B ω) e t i - i = -i ↔
        jarAncestor (N ω) (B ω) e t i = 0 := by omega
    simp only [Function.comp_apply, F, G, X, Z, indicator, mem_ofPred_eq, hw, zero_add, he]
    split_ifs <;> rfl
  have hH (i : ℤ) : F i ∘ X =ᵐ[P] H i := by
    filter_upwards [(depth_and_good h.1).2] with ω hw
    simp only [Function.comp_apply, F, H, X, Z, indicator, mem_ofPred_eq, ha _ hw]
    split_ifs <;> rfl
  have mG (i : ℤ) := (hLaw i).aemeasurable_fst.congr (hG i)
  have mH (i : ℤ) := (hLaw i).aemeasurable_snd.congr (hH i)
  have incoming : jarIncoming e t U ∘ X = fun ω => ∑' i, G i ω := by
    funext ω
    simp only [Function.comp_apply, jarIncoming]
    apply tsum_congr
    intro i
    unfold G
    by_cases hi : Z ω i = 0
    · rw [indicator_of_mem (show i ∈ jarDescendants (N ω) (B ω) e t from hi),
        indicator_of_mem (show ω ∈ {v | Z v i = 0} from hi)]
    · rw [indicator_of_notMem (show i ∉ jarDescendants (N ω) (B ω) e t from hi),
        indicator_of_notMem (show ω ∉ {v | Z v i = 0} from hi)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [incoming]
    exact AEMeasurable.tsum mG
  · change (∫⁻ ω, (jarIncoming e t U ∘ X) ω ∂P) = _
    rw [incoming, lintegral_tsum mG]
  · intro i
    exact (lintegral_congr_ae (hG i).symm).trans
      ((hLaw i).lintegral_eq.trans (lintegral_congr_ae (hH i)))
  · change (∑' i, ∫⁻ ω, H i ω ∂P) = _
    rw [← lintegral_tsum mH]
    apply lintegral_congr
    intro ω
    rw [tsum_eq_single (-(Z ω 0))]
    · simp [H]
    intro i hi
    exact indicator_of_notMem (show ω ∉ {v | Z v 0 = -i} from
      fun h' => hi (by change Z ω 0 = -i at h'; omega)) _

end TetrominoDeposition.EveryJar.Ancestry
