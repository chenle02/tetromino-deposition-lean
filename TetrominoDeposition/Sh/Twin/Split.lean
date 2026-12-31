/-
Le Chen. T:sh-order. The second slab is independent of the pinned middle profile.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Twin.Laws
public import TetrominoDeposition.Sh.Response.Age
public import TetrominoDeposition.Endgame.TripleMiddleClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Twin

open Graphical Cell Endgame
open Ages (repin)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {ρ v : ℝ}

/-- The counts after time a have the law of the counts and are independent of the record to a. -/
lemma restart (hN : Clocks P N) (a : Time) :
    P.map (fun ω => laterCounts a (N ω)) = P.map N ∧
    IndepFun (fun ω => laterCounts a (N ω)) (fun ω => stopped (N ω) (marks full) a) P := by
  have hc : MarkedClocks 1 P (Response.bare N).N (Response.bare N).A :=
    all_true (pathLayer.1 _ P N hN (1, true) (.inr rfl))
  obtain ⟨hi, he⟩ := markedRestart.2 (cellLaw 1) _ P N (fun _ => marks full) (cell_inputs hc) a
  have m : Measurable fun z : (Counts × Marks) × ScoreField => z.1.1 := measurable_fst.fst
  refine ⟨(he.comp m).map_eq, ?_⟩
  exact hi.symm.comp (φ := fun z : (Counts × Marks) × ScoreField => z.1.1) (ψ := Prod.fst) m
    measurable_fst

/-- The product law of a read of the future and a read of the past with an independent input. -/
lemma product_read {U V F : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace F]
    {f : Ω → U} {k : Ω → V} {h : V × Profile ℝ → F}
    (hf : Measurable f) (hk : Measurable k) (hi : IndepFun f k P) (hh : Measurable h) :
    (ν.prod P).map (fun w => (f w.2, h (k w.2, w.1))) =
      (P.map f).prod ((ν.prod P).map fun w => h (k w.2, w.1)) := by
  have e := Triple.AtCut.read_product ν hf hk hi hh
  have m : Measurable fun w : Ω × Profile ℝ => h (k w.1, w.2) :=
    hh.comp ((hk.comp measurable_fst).prodMk measurable_snd)
  have s : P.prod ν = (ν.prod P).map Prod.swap := Measure.prod_swap.symm
  rw [s] at e
  have a := Measure.map_map (μ := ν.prod P) ((hf.comp measurable_fst).prodMk m) measurable_swap
  have b := Measure.map_map (μ := ν.prod P) m measurable_swap
  exact a.symm.trans (e.trans (congrArg _ b))

lemma repin_read (ρ : ℝ) (s : Time) : ∃ R : (Counts × Marks) × Profile ℝ → Profile ℝ,
    Measurable R ∧ ∀ n X, repin (run ρ n full 0 X s) = R (stopped n (marks full) s, X) := by
  choose f hf e using fun y => causal ρ 0 s y
  refine ⟨fun z i => f i z - f 0 z, Measurable.of_eval fun i => (hf i).sub (hf 0), ?_⟩
  intro n X
  funext i
  simp only [repin, run, e]

/-- The row into zero reaches zero from itself, by the stay. -/
lemma row_zero (hρ : ρ ∈ Icc (0 : ℝ) 1) {n : Counts} (hn : good n) (t : Time) (y : ℤ) :
    (rowAt ρ v id 0 t y n y).1 = true := by
  obtain ⟨-, h0, -⟩ := ((pathLayer.{0}.2.2.2.2.1 ρ hρ).2 n hn full).2 0 t bot_le y
  unfold rowAt
  split
  · next h =>
    have h' : best ρ n full 0 t y y = ⊥ := h
    rw [h'] at h0
    exact absurd h0 (by simp)
  · rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma profile_ae (hp : ∀ᵐ X ∂ν, X 0 = 0) (n : ℕ) : ∀ᵐ w ∂ν.prod P,
    Triple.profile (slabMiddle ρ v N n w) = repin (run ρ (N w.2) full 0 w.1 n) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with w h
  funext i
  simp only [Triple.profile, slabMiddle, gainAt, slabGain, centred, repin, h]
  ring

/-- Unit W7, the clauses on the second row. -/
theorem second_slab (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hp : ∀ᵐ X ∂ν, X 0 = 0)
    (r : ℕ → ℕ) : (twoSlabLaws ρ v ν r P N).SecondSlab ν := by
  intro n
  have mM : AEMeasurable (slabMiddle ρ v N n) (ν.prod P) := (middle_fit hρ n).pair_ae hN
  have mF : AEMeasurable (slabFresh ρ v N n) (ν.prod P) := (fresh_fit hρ n).pair_ae hN
  obtain ⟨R, hR, eR⟩ := row_fit (v := v) hρ n 0
  have rowLaw : P.map (rowAt ρ v N 0 n 0) = P.map fun ω => R (N ω) :=
    Measure.map_congr ((depth_and_good hN).2.mono fun ω hω => (eR _ hω).symm)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change ((ν.prod P).map (slabMiddle ρ v N n)).map (fun s => s.2.1) = ν
    rw [AEMeasurable.map_map_of_aemeasurable (g := fun s : Triple.MiddleSample => s.2.1)
      (measurable_fst.comp measurable_snd).aemeasurable mM]
    change (ν.prod P).map Prod.fst = ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · obtain ⟨law, ind⟩ := restart hN n
    obtain ⟨h, hh, eh⟩ := repin_read ρ n
    have mL : Measurable fun ω => laterCounts n (N ω) := (laterCounts_meas n).comp hN.1
    have mS : Measurable fun ω => stopped (N ω) (marks full) n :=
      (measurable_stopped n).comp (hN.1.prodMk measurable_const)
    have key := product_read (ν := ν) (hR.comp mL) mS (ind.comp hR measurable_id) hh
    have e1 : P.map (R ∘ fun ω => laterCounts n (N ω)) = P.map (rowAt ρ v N 0 n 0) := by
      rw [rowLaw, ← Measure.map_map hR mL, law, Measure.map_map hR hN.1]
      rfl
    have e2 : (ν.prod P).map (fun w => h (stopped (N w.2) (marks full) n, w.1)) =
        (ν.prod P).map fun w => repin (run ρ (N w.2) full 0 w.1 n) := by
      simp only [eh]
    rw [e1, e2] at key
    refine Eq.trans ?_ key
    change ((ν.prod P).map (slabMiddle ρ v N n)).map (fun s => (s.1, Triple.profile s)) = _
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_fst.prodMk Triple.measurable_profile).aemeasurable mM]
    refine Measure.map_congr ?_
    filter_upwards [Gains.good_ae hN ν, profile_ae (P := P) (N := N) (ρ := ρ) (v := v) hp n]
      with w hw e
    refine Prod.ext ?_ (e.trans (eh _ _))
    have hl := (slabPaths.2.2.2.2.2.2.1 ρ hρ _ hw full n).1
    change rowAt ρ v id n (2 * (n : Time)) 0 (N w.2) = R (laterCounts n (N w.2))
    rw [two_mul, row_later hρ hw]
    exact (eR _ hl).symm
  · change ((ν.prod P).map (slabFresh ρ v N n)).map (fun s => (s.1, s.2.1)) =
      (P.map (rowAt ρ v N 0 n 0)).prod ν
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_fst.prodMk measurable_snd.fst).aemeasurable mF]
    have a := (row_fit (v := v) hρ n 0).ae hN
    have e := Measure.map_prod_map_of_aemeasurable ν P
      (aemeasurable_id : AEMeasurable (id : Profile ℝ → Profile ℝ) ν) a
    rw [Measure.map_id] at e
    have s := congrArg (Measure.map Prod.swap) e
    rw [Measure.prod_swap] at s
    refine Eq.trans ?_ s.symm
    have j : AEMeasurable (Prod.map id fun ω => rowAt ρ v id 0 n 0 (N ω)) (ν.prod P) :=
      (measurable_fst.aemeasurable).prodMk
        (a.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable j]
    rfl
  · intro q
    change ∀ᵐ a ∂P.map (rowAt ρ v N 0 n 0), _
    have z : ∀ᵐ a ∂P.map (fun ω => R (N ω)), (a 0).1 = true := by
      have m : Measurable fun a : Offers.Row => (a 0).1 := (measurable_pi_apply 0).fst
      refine (ae_map_iff (p := fun a : Offers.Row => (a 0).1 = true)
        (hR.comp hN.1).aemeasurable (m (measurableSet_singleton true))).2 ?_
      filter_upwards [(depth_and_good hN).2] with ω hω
      have q := eR _ hω
      change (R (N ω) 0).1 = true
      rw [q]
      exact row_zero hρ hω n 0
    rw [rowLaw]
    exact z.mono fun a h => ⟨0, Finset.mem_filter.mpr ⟨Offers.zero_in _, h⟩⟩

end TetrominoDeposition.Sh.Twin
