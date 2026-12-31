/-
Le Chen. T:sh-order. The seven sample maps are measurable almost everywhere, and
their laws are the same on every clock space. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Twin.Fit
public import TetrominoDeposition.Mix.Frac.ScoreLimit
public import TetrominoDeposition.Endgame.TripleFarLaws

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Twin

open Graphical Cell Endgame
open Ages (repin)

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω' → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {ρ v : ℝ}

omit [IsProbabilityMeasure P] in
lemma load_meas (hN : Clocks P N) : Measurable fun w : Profile ℝ × Ω => ((w.1, N w.2) : Pair) :=
  measurable_fst.prodMk (hN.1.comp measurable_snd)

lemma Fit.ae {f : Counts → E} (h : Fit id f) (hN : Clocks P N) :
    AEMeasurable (fun ω => f (N ω)) P := by
  obtain ⟨R, hR, e⟩ := h
  exact (hR.comp hN.1).aemeasurable.congr ((depth_and_good hN).2.mono fun ω hω => e _ hω)

lemma Fit.law {f : Counts → E} (h : Fit id f) (hN : Clocks P N) (hM : Clocks Q M) :
    P.map (fun ω => f (N ω)) = Q.map fun ω => f (M ω) := by
  obtain ⟨R, hR, e⟩ := h
  have a : P.map (fun ω => f (N ω)) = (P.map N).map R := by
    rw [Measure.map_map hR hN.1]
    exact Measure.map_congr ((depth_and_good hN).2.mono fun ω hω => (e _ hω).symm)
  have b : Q.map (fun ω => f (M ω)) = (Q.map M).map R := by
    rw [Measure.map_map hR hM.1]
    exact Measure.map_congr ((depth_and_good hM).2.mono fun ω hω => (e _ hω).symm)
  rw [a, b, Mix.Frac.clock_law hN hM]

lemma Fit.pair_ae {f : Pair → E} (h : Fit Prod.snd f) (hN : Clocks P N) :
    AEMeasurable (fun w : Profile ℝ × Ω => f (w.1, N w.2)) (ν.prod P) := by
  obtain ⟨R, hR, e⟩ := h
  exact (hR.comp (load_meas hN)).aemeasurable.congr
    ((Gains.good_ae hN ν).mono fun w hw => e (w.1, N w.2) hw)

lemma Fit.pair_law {f : Pair → E} (h : Fit Prod.snd f) (hN : Clocks P N) (hM : Clocks Q M) :
    (ν.prod P).map (fun w => f (w.1, N w.2)) = (ν.prod Q).map fun w => f (w.1, M w.2) := by
  obtain ⟨R, hR, e⟩ := h
  have a : (ν.prod P).map (fun w => f (w.1, N w.2)) = (ν.prod (P.map N)).map R := by
    have m := (MeasurePreserving.id ν).prod (⟨hN.1, rfl⟩ : MeasurePreserving N P (P.map N))
    rw [← m.map_eq, Measure.map_map hR m.measurable]
    exact Measure.map_congr ((Gains.good_ae hN ν).mono fun w hw => (e (w.1, N w.2) hw).symm)
  have b : (ν.prod Q).map (fun w => f (w.1, M w.2)) = (ν.prod (Q.map M)).map R := by
    have m := (MeasurePreserving.id ν).prod (⟨hM.1, rfl⟩ : MeasurePreserving M Q (Q.map M))
    rw [← m.map_eq, Measure.map_map hR m.measurable]
    exact Measure.map_congr ((Gains.good_ae hM ν).mono fun w hw => (e (w.1, M w.2) hw).symm)
  rw [a, b, Mix.Frac.clock_law hN hM]

lemma rows_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Fit id fun (c : Counts) y => rowAt ρ v id 0 n y c := .pi fun y => row_fit hρ n y

lemma age_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (s : Time) :
    Fit Prod.snd fun w : Pair => (w.1, gainAt ρ v id s 0 w) :=
  (Fit.of_meas measurable_fst).prodMk (gain_fit hρ s 0)

lemma far_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (n r : ℕ) :
    Fit Prod.snd (slabFar ρ v (id : Counts → Counts) n r) := by
  have e := (middle_fit (v := v) hρ n).comp (Triple.measurable_readEnds r)
  exact (e.comp measurable_fst).prodMk ((e.comp measurable_snd).prodMk (cuts_fit hρ n r))

/-- Almost everywhere measurability of the seven maps of `twoSlabLaws`. So these laws are the
distributions of the samples, which `Probable` alone would not show. -/
theorem maps_ae (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (n r : ℕ) :
    AEMeasurable (fun ω y => rowAt ρ v N 0 n y ω) P ∧
    AEMeasurable (rowAt ρ v N 0 n 0) P ∧
    AEMeasurable (fun w : Profile ℝ × Ω => repin (run ρ (N w.2) full 0 w.1 n)) (ν.prod P) ∧
    AEMeasurable (slabMiddle ρ v N n) (ν.prod P) ∧
    AEMeasurable (slabFresh ρ v N n) (ν.prod P) ∧
    AEMeasurable (fun w => (w.1, gainAt ρ v N n 0 w)) (ν.prod P) ∧
    AEMeasurable (slabFar ρ v N n r) (ν.prod P) :=
  ⟨(rows_fit hρ n).ae hN, (row_fit hρ n 0).ae hN, (pinned_fit hρ n).pair_ae hN,
    (middle_fit hρ n).pair_ae hN, (fresh_fit hρ n).pair_ae hN, (age_fit hρ n).pair_ae hN,
    (far_fit hρ n r).pair_ae hN⟩

theorem laws_eq (hN : Clocks P N) (hM : Clocks Q M) (hρ : ρ ∈ Icc (0 : ℝ) 1) (r : ℕ → ℕ) :
    twoSlabLaws ρ v ν r P N = twoSlabLaws ρ v ν r Q M := by
  unfold twoSlabLaws
  congr 1
  · exact funext fun n => (rows_fit hρ n).law hN hM
  · exact funext fun n => (row_fit hρ n 0).law hN hM
  · exact funext fun n => (pinned_fit hρ n).pair_law hN hM
  · exact funext fun n => (middle_fit hρ n).pair_law hN hM
  · exact funext fun n => (fresh_fit hρ n).pair_law hN hM
  · exact funext fun n => (age_fit hρ n).pair_law hN hM
  · exact funext fun n => (far_fit hρ n (r n)).pair_law hN hM

theorem probable (ρ v : ℝ) (r : ℕ → ℕ) : (twoSlabLaws ρ v ν r P N).Probable := by
  intro n
  simp only [twoSlabLaws]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

/-- The covariance at age m and distance s, read from the law of (walk, gain). -/
theorem age_cov (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (r : ℕ → ℕ) (m s : ℕ) :
    Triple.ageCov (twoSlabLaws ρ v ν r P N).age m s = slabGainCov ρ v ν P N m s := by
  have d : Measurable fun w : Triple.AgeSample => (w.1 s - w.1 (-(s : ℤ))) ^ 2 := by fun_prop
  exact covariance_map_fun measurable_snd.aestronglyMeasurable d.aestronglyMeasurable
    ((age_fit hρ m).pair_ae hN)

end TetrominoDeposition.Sh.Twin
