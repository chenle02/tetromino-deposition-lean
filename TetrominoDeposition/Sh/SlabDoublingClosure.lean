/-
Le Chen. T:sh-order. The response depends on the clocks through their law only,
and it doubles with the age. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.SlabDoublingTarget
public import TetrominoDeposition.Sh.TwoSlabsClosure
public import TetrominoDeposition.Sh.SlabResponseClosure
public import TetrominoDeposition.Endgame.TripleAssemblyClosure
public import TetrominoDeposition.Endgame.TripleRestrictionClosure
public import TetrominoDeposition.Endgame.TripleFarClosure
public import TetrominoDeposition.Endgame.DoubleCurvatureClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

namespace Twin

lemma tilt_fit {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (v h : ℝ) (s : Time) :
    Fit Prod.snd (tiltValue ρ v (id : Counts → Counts) s h) := by
  have m : Measurable fun w : Pair => ((fun i => w.1 i + h * (i : ℝ), w.2) : Pair) := by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_snd
    exact ((measurable_pi_apply i).comp measurable_fst).add_const _
  have f := (run_fit hρ s 0).pull (g' := (Prod.snd : Pair → Counts)) m fun _ h => h
  exact Fit.comp (k := fun x : ℝ => x - ((s : ℝ) - (0 : Time)) * v) (measurable_id.sub_const _) f

/-- Any two clock spaces give the same response at every age. -/
theorem response_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {N : Ω → Counts}
    {M : Ω' → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {ρ : ℝ} (hN : Clocks P N)
    (hM : Clocks Q M) (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) (s : Time) :
    slabResponse ρ v ν P N s = slabResponse ρ v ν Q M s := by
  have e : slopeMean ρ v ν P N s = slopeMean ρ v ν Q M s := by
    funext h
    have f := tilt_fit hρ v h s
    have a := integral_map (f := fun x : ℝ => x) (f.pair_ae (ν := ν) hN)
      aestronglyMeasurable_id
    have b := integral_map (f := fun x : ℝ => x) (f.pair_ae (ν := ν) hM)
      aestronglyMeasurable_id
    rw [f.pair_law hN hM] at a
    exact a.symm.trans b
  rw [slabResponse, slabResponse, e]

end Twin

open Twin

/-- Unit W8. -/
theorem slabDoubling : SlabDoubling.{u} := by
  intro ρ hρ v b A C c t₀ hA hC hc hb σ _ hp ho hi ν _ D hD hw hν d d₀ ε e h1 h2 h3 h4 cmp
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N ∧ SlabTails ρ v b C c t₀ P N
  swap
  · exact ⟨1, 1, 0, one_pos, one_pos, fun Ω _ P i N hN hT => (ex ⟨Ω, _, P, i, N, hN, hT⟩).elim⟩
  obtain ⟨Ω, _, P, _, N, hN, hT⟩ := ex
  obtain ⟨gσ, -, cσ⟩ := slabRestriction.{u} ρ hρ v b A C c t₀ hA hC hc hb σ ho
  obtain ⟨gν, dν, cν⟩ := slabRestriction.{u} ρ hρ v b A C c t₀ hA hC hc hb ν hν
  have h5 := (slabResponseUpper.{u} ρ hρ v b A C c t₀ hA hC hc hb ν D hD hw gν dν).2.1
  obtain ⟨L, hL, h⟩ :=
    twoSlabs.{u} ρ hρ v b A C c t₀ hA hC hc hb σ hp ho hi gσ cσ ν D hD hw gν cν ε h1
  obtain ⟨-, sec, cov, h⟩ := h Ω P N hN
  obtain ⟨fst, g, en, ra, ag, cu, se⟩ := h hT
  obtain ⟨f1, f2⟩ := fst d₀ e (h1.trans h2) (by linarith)
  have p1 := fun n => (hL n).1
  have p2 := fun n => (hL n).2.1
  have p3 := fun n => (hL n).2.2.1
  have p4 := fun n => (hL n).2.2.2.1
  have p5 := fun n => (hL n).2.2.2.2.1
  have p6 := fun n => (hL n).2.2.2.2.2.1
  have p7 := fun n => (hL n).2.2.2.2.2.2
  have big := (eventually_ge_atTop ⌈t₀⌉₊).mono fun n (hn : ⌈t₀⌉₊ ≤ n) => hb n (Nat.ceil_le.1 hn)
  have hs : Doubling.Scale (fun n => b n) :=
    ⟨A, hA, big.mono fun n hn => ⟨hn.1, by exact_mod_cast hn.2.2.2⟩⟩
  have hn : ∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ) := big.mono fun n hn => hn.2.1
  have mν : ∀ᶠ n : ℕ in atTop, (L.middle n).map (fun s => s.2.1) = ν :=
    .of_forall fun n => (sec n).1.1
  have gc : Doubling.GaussCov D (fun n => slabResponse ρ v ν P N n) (fun n => b n)
      (Triple.ageCov L.age) := by
    intro M hM
    obtain ⟨K, t₁, hK, h⟩ := h5 M hM
    refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_ge_atTop ⌈t₁⌉₊] with t ht r hr
    rw [cov]
    exact h Ω P N hN hT t (Nat.ceil_le.1 ht) r hr
  obtain ⟨lo, u1, u2⟩ := tripleRestriction _ ε h1 hs hn L.middle L.fresh g en ra
  obtain ⟨i1, i2, cp⟩ := tripleAssembly _ d d₀ ε e D hs h1 h2 h3 h4 hD σ ν L.pinned L.rows L.row
    L.middle L.fresh hw hp cmp f1 f2 (.of_forall fun n => ⟨(sec n).1, (sec n).2 _⟩) g en lo
  obtain ⟨fr, fa⟩ := tripleFar _ ε D h1 hs hn ν L.middle L.fresh L.age L.far hw mν ag g en cu se
  have := i1
  have := i2
  obtain ⟨δ, K, hδ, hK, all⟩ :=
    doubleCurvature D ε e hD h1 h4 _ _ (Triple.ageCov L.age) hs gc _ _ _ _ cp u1 u2 fr fa
  obtain ⟨n₀, all⟩ := eventually_atTop.1 all
  refine ⟨δ, K, n₀, hδ, hK, fun Ω' _ Q _ M hM _ t ht => ?_⟩
  beta_reduce
  rw [response_eq hM hN hρ, response_eq hM hN hρ]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using all t (by exact_mod_cast ht)

end TetrominoDeposition.Sh
