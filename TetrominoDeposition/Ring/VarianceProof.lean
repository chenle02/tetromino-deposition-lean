/-
Le Chen. Proof of P:ring-variance, the variance decomposition on a ring. Book, Chapter 1. The
terms depend on the law of the launches only. Compare the given space with one that carries an
infinite sequence of launches, or clocks at all integers.
-/
module

public import TetrominoDeposition.Ring.VarianceLaunch
public import TetrominoDeposition.Ring.VarianceClocks
public import TetrominoDeposition.Ring.ModelClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T}

/-- The decomposition passes to any profile with the same law. -/
lemma VarianceSum.of_ident {H' : T → Surface L} {H : S → Surface L}
    (h : IdentDistrib H' H Q P) (hs : Statistics Q H') : VarianceSum P H := by
  have mm : Measurable (mean (L := L)) := by unfold mean; fun_prop
  have mw : Measurable (widthSq (L := L)) := by unfold widthSq; fun_prop
  have a := h.comp (measurable_pi_apply (0 : ZMod L))
  have b := h.comp mw
  have c := h.comp mm
  obtain ⟨-, -, h0, hm, hw, he⟩ := hs
  refine ⟨a.memLp_iff.mp (h0 0), b.integrable_iff.mp hw, c.memLp_iff.mp hm, ?_⟩
  exact a.variance_eq.symm.trans (he.trans (congrArg₂ (· + ·) b.integral_eq c.variance_eq))

/-- The law of a sequence of independent marks. -/
lemma RingMarks.joint_law [IsProbabilityMeasure P] {ι : Type} [Countable ι] {μ : Measure Mark}
    [IsProbabilityMeasure μ] {G : S → ι → Mark} (h : RingMarks μ P G) :
    HasLaw G (Measure.infinitePi fun _ : ι => μ) P := by
  have m : AEMeasurable G P := aemeasurable_pi_iff.mpr fun k => (h.2 k).aemeasurable
  refine ⟨m, ((iIndepFun_iff_map_fun_eq_infinitePi_map₀ m).mp h.1).trans ?_⟩
  simp_rw [fun k => (h.2 k).map_eq]

section Count

variable [IsProbabilityMeasure P] {μ : Measure Mark} [IsProbabilityMeasure μ]

theorem count_variance (ha : Admissible L μ) {n : ℕ} {X : S → Fin n → ZMod L}
    {G : S → Fin n → Mark} (h : CountRun μ P n X G) :
    VarianceSum P fun ω => dropProfile (X ω) (G ω) := by
  let ν : Measure (Letter L) := letterLaw L μ
  have : IsProbabilityMeasure ν := by unfold ν letterLaw; infer_instance
  let R : Measure (ℕ → Letter L) := Measure.infinitePi fun _ => ν
  have hz : IID R ν (id : (ℕ → Letter L) → ℕ → Letter L) :=
    ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
      fun k => (eval_preserving ν k).hasLaw⟩
  have h1 : HasLaw (fun ω => (X ω, G ω))
      ((Measure.pi fun _ : Fin n => uniformOn (univ : Set (ZMod L))).prod
        (Measure.pi fun _ : Fin n => μ)) P :=
    IndepFun.hasLaw_prod (iIndepFun.hasLaw_pi h.2.1 h.1)
      (iIndepFun.hasLaw_pi h.2.2.1.2 h.2.2.1.1) h.2.2.2
  have h2 : HasLaw (fun (z : ℕ → Letter L) =>
      ((fun k : Fin n => (z k).1), (fun k : Fin n => (z k).2)))
      ((Measure.pi fun _ : Fin n => uniformOn (univ : Set (ZMod L))).prod
        (Measure.pi fun _ : Fin n => μ)) R :=
    (measurePreserving_arrowProdEquivProdArrow (ZMod L) Mark (Fin n)
      (fun _ => uniformOn (univ : Set (ZMod L))) (fun _ => μ)).hasLaw.comp (hz.prefix_law n)
  have mf : Measurable fun p : (Fin n → ZMod L) × (Fin n → Mark) => dropProfile p.1 p.2 :=
    measurable_of_countable _
  have e := (h2.identDistrib h1).comp mf
  refine VarianceSum.of_ident e ?_
  have hs := statistics_fixed (wordDynamics ha.1) ha hz n
  have ef : (fun z : ℕ → Letter L => height (id z) n) =
      (fun p : (Fin n → ZMod L) × (Fin n → Mark) => dropProfile p.1 p.2) ∘
        fun z => ((fun k : Fin n => (z k).1), (fun k : Fin n => (z k).2)) :=
    funext fun z => (dropProfile_height z n).symm
  rwa [ef] at hs

end Count

section Clock

variable [IsProbabilityMeasure P] {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- The ranked profile at time t, from the clocks and the marks. -/
def rankedProfile (t : Time) (p : SiteCounts L × (ℕ → Mark)) : Surface L :=
  height (fun k => (anchor p.1 k, p.2 k)) (total p.1 t)

lemma rankedProfile_meas (t : Time) : Measurable (rankedProfile (L := L) t) := by
  have mk : Measurable fun p : SiteCounts L × (ℕ → Mark) => total p.1 t :=
    (total_meas L).eval.comp measurable_fst
  have mz : Measurable fun p : SiteCounts L × (ℕ → Mark) =>
      (fun k => (anchor p.1 k, p.2 k) : ℕ → Letter L) :=
    Measurable.of_eval fun k => ((anchor_meas L).eval.comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  exact (height_meas L).comp (mk.prodMk mz)

theorem clock_variance (ha : Admissible L μ) {t : Time} {N : S → SiteCounts L}
    {G : S → ℕ → Mark} {H : S → Surface L} (h : ClockRun μ P t N G H) : VarianceSum P H := by
  obtain ⟨hN, hG, hi, hH⟩ := h
  obtain ⟨T, _, Q, _, R, _, hR⟩ := inputs_exist.{0} μ
  let M : Measure Marks := Measure.infinitePi fun _ => μ
  have hw := clocks_added hN hR.1
  have h1 : MeasurePreserving Prod.fst ((P.prod Q).prod M) (P.prod Q) := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd ((P.prod Q).prod M) M := measurePreserving_snd
  have hB : RingMarks μ ((P.prod Q).prod M) (fun ω : (S × T) × Marks => ω.2) :=
    ⟨pull_indep h2 (fun i => measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)),
      fun i => ((eval_preserving μ i).comp h2).hasLaw⟩
  have hI : Inputs μ ((P.prod Q).prod M)
      ((fun ω : S × T => addClocks (N ω.1) (R ω.2)) ∘ Prod.fst) Prod.snd :=
    ⟨pull_clocks hw h1, measurable_snd, indepFun_prod hw.1 measurable_id, hB.1, hB.2⟩
  -- the ranks give back the counts of the given clocks
  have hr : ∀ᵐ ω ∂P, RanksCount (N ω) := by
    have := Measure.ae_ae_of_ae_prod (regular_ae hw)
    filter_upwards [this] with ω hω
    obtain ⟨ω', hω'⟩ := hω.exists
    intro s i
    simpa only [sites_addClocks] using histogram (L := L) hω' s i
  have hs := (((clock_law ha hI).2.2.2.2.2.2.2) t).2.2
  -- both spaces carry the same law of clocks and marks
  have hrow : RingMarks μ ((P.prod Q).prod M)
      (fun (ω : (S × T) × Marks) (k : ℕ) => ω.2 (0, k)) :=
    ⟨hB.1.precomp (g := fun k : ℕ => ((0 : ℤ), k)) (fun _ _ e => (Prod.mk.inj e).2),
      fun k => hB.2 (0, k)⟩
  have lN : HasLaw N (P.map N) P := hasLaw_map hN.1.aemeasurable
  have l1 := hi.hasLaw_prod lN hG.joint_law
  have l2 : HasLaw (fun ω : (S × T) × Marks => (N ω.1.1, fun k : ℕ => ω.2 (0, k)))
      ((P.map N).prod (Measure.infinitePi fun _ : ℕ => μ)) ((P.prod Q).prod M) :=
    IndepFun.hasLaw_prod
      (lN.comp ((measurePreserving_fst (μ := P) (ν := Q)).comp h1).hasLaw) hrow.joint_law
      (indepFun_prod (hN.1.comp measurable_fst)
        (Measurable.of_eval fun k : ℕ => measurable_pi_apply ((0 : ℤ), k)))
  have e := (l2.identDistrib l1).comp (rankedProfile_meas t)
  have eH : H =ᵐ[P] rankedProfile t ∘ fun ω => (N ω, G ω) := by
    filter_upwards [hH, hr] with ω hω hc
    obtain ⟨m, x, τ, hx, hp⟩ := hω
    exact hp.trans (hx.profile_eq hc (G ω))
  have e' := e.trans (IdentDistrib.of_ae_eq e.aemeasurable_snd eH.symm)
  refine VarianceSum.of_ident e' ?_
  simpa only [Function.comp_def, sites_addClocks, rankedProfile] using hs

end Clock

/-- P:ring-variance: Var H(0) = E W² + Var H̄, for every jar and every
admissible ring, at a fixed count and at a fixed time. -/
theorem ringVariance.{u} : RingVarianceTarget.{u} := by
  intro L _ μ _ ha S _ P _
  exact ⟨fun _ _ _ _ h => count_variance ha h, fun _ _ _ _ h => clock_variance ha h⟩

end TetrominoDeposition.Ring
