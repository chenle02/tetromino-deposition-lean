/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The gradient moment bound at every age. One
ring at the origin gains q_0, which bounds the mean absolute gradient by the increments of the
mean score. The distance of the gradient from the slope is subadditive in the age by the
contraction. Both are summed over a grid of [0,t] whose mesh tends to zero. This replaces the
Poisson compensation of the book. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Restart

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The line of slope e. -/
def line (e : ℝ) : Profile ℝ := fun x => e * x

/-- The gradients at age t and those of the line, read from the clocks. -/
def ageField (t : Time) (e : ℝ) (n : Counts) : ℤ → ℝ × ℝ :=
  gradPair (flowOf n (line e) t, line e)

lemma ageField_measurable (hp : PathMaxima) (t : Time) (e : ℝ) : Measurable (ageField t e) := by
  have h : Measurable (fun n : Counts => flowOf n (line e) t) :=
    Measurable.of_eval fun y => (flowAt_measurable hp t y).comp
      (measurable_const.prodMk measurable_id)
  exact gradPair_measurable.comp (h.prodMk measurable_const)

lemma ageField_shift (hp : PathMaxima) {n : Counts} (hn : good n) (t : Time) (e : ℝ) (d : ℤ) :
    ageField t e (shift d n) = shift d (ageField t e n) := by
  have h1 : shift d (fun x => line e x + -(e * d)) = line e := by
    funext x; simp only [shift, line]; push_cast; ring
  have h2 : flowOf (shift d n) (line e) t = fun y => flowOf n (line e) t (y + d) + -(e * d) := by
    have k := translate_flow reads_one hn (marks full) d 0 (fun x => line e x + -(e * d)) t
    rw [h1] at k
    change flowOf (shift d n) (line e) t = shift d (flowOf n (fun x => line e x + -(e * d)) t) at k
    rw [k, flow_add_const hp hn]
    rfl
  funext i
  have e1 : i + 1 + d = i + d + 1 := by ring
  refine Prod.ext ?_ ?_
  · simp only [ageField, gradPair, grad, shift, h2, e1]; ring
  · simp only [ageField, gradPair, grad, shift, line]; push_cast; ring

/-- The gradients at each age are stationary in space. -/
lemma ageField_law (hp : PathMaxima) (hc : Clocks P N) (t : Time) (e : ℝ) (d : ℤ) :
    IdentDistrib (fun ω => shift d (ageField t e (N ω))) (fun ω => ageField t e (N ω)) P P := by
  have hm := ageField_measurable hp t e
  have k := ((catalogue_input_shift (full_inputs hc) d).comp measurable_fst).comp hm
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq ?_ ?_) k
  · exact ((Measurable.of_eval fun x => measurable_pi_apply (x + d) :
      Measurable (shift d : (ℤ → ℝ × ℝ) → _)).comp (hm.comp hc.1)).aemeasurable
  · filter_upwards [search_event hc] with ω hω
    exact (ageField_shift hp hω.1 t e d).symm

omit [MeasurableSpace Ω] in
lemma score_flow (hs : ScoreMaxima) {ω : Ω} (hn : good (N ω)) (t : Time) (e : ℝ) (i : ℤ) :
    anchorScore N t e i ω = flowOf (N ω) (line e) t i - e * i :=
  ((hs 1 (by simp) (N ω) hn full i (initialWindow t) e).1).symm

/-- The integrability and the mean bound of E1, for the heights themselves. -/
lemma height_integrable (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    (t : Time) (e : ℝ) (i : ℤ) : Integrable (fun ω => flowOf (N ω) (line e) t i) P := by
  refine ((hi t e i).add (integrable_const (e * i))).congr ?_
  filter_upwards [search_event hc] with ω hω
  simp only [Pi.add_apply]
  rw [score_flow hs hω.1]
  ring

def height (P : Measure Ω) (N : Ω → Counts) (e : ℝ) (t : Time) : ℝ :=
  ∫ ω, flowOf (N ω) (line e) t 0 ∂P

omit [IsProbabilityMeasure P] in
lemma height_mean [IsProbabilityMeasure P] (hs : ScoreMaxima) (hc : Clocks P N) (e : ℝ) (t : Time) :
    height P N e t = anchorMean P N t e := by
  refine integral_congr_ae ?_
  filter_upwards [search_event hc] with ω hω
  rw [score_flow hs hω.1]
  simp

lemma flow_start {n : Counts} (hn : good n) (h : Profile ℝ) : flowOf n h 0 = h :=
  flow_init reads_one hn.1 (marks full) h le_rfl

lemma height_zero (hc : Clocks P N) (e : ℝ) : height P N e 0 = 0 := by
  unfold height
  rw [integral_congr_ae (g := fun _ => (0:ℝ)) ?_, integral_zero]
  filter_upwards [search_event hc] with ω hω
  rw [flow_start hω.1]
  simp [line]

/-- The pair of the age-t profile and the line. -/
def agePair (N : Ω → Counts) (t : Time) (e : ℝ) (ω : Ω) : Pair := (flowOf (N ω) (line e) t, line e)

omit [IsProbabilityMeasure P] in
lemma agePair_measurable (hp : PathMaxima) (hc : Clocks P N) (t : Time) (e : ℝ) :
    Measurable (agePair N t e) := (flow_measurable hp hc _ t).prodMk measurable_const

lemma agePair_stationary (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P) (t : Time) (e : ℝ) :
    JointlyStationary (P.map (agePair N t e)) := by
  have hA := agePair_measurable hp hc t e
  refine ⟨fun d => ?_, ?_, ?_⟩
  · have hsh : Measurable (fun p : Pair => shift d (gradPair p)) :=
      (Measurable.of_eval fun x => measurable_pi_apply (x + d) :
        Measurable (shift d : (ℤ → ℝ × ℝ) → _)).comp gradPair_measurable
    refine ⟨hsh.aemeasurable, ?_⟩
    rw [Measure.map_map hsh hA, Measure.map_map gradPair_measurable hA]
    exact (ageField_law hp hc t e d).map_eq
  · refine (integrable_map_measure
      ((grad_measurable 0).comp measurable_fst).aestronglyMeasurable hA.aemeasurable).2 ?_
    exact (height_integrable hs hc hi t e (0+1)).sub (height_integrable hs hc hi t e 0)
  · refine (integrable_map_measure
      ((grad_measurable 0).comp measurable_snd).aestronglyMeasurable hA.aemeasurable).2 ?_
    exact integrable_const (grad (line e) 0)

/-- E|w_t^e(0) - e|. -/
def moment (P : Measure Ω) (N : Ω → Counts) (e : ℝ) (t : Time) : ℝ :=
  ∫ ω, |anchorBond N t e 0 ω - e| ∂P

lemma bond_integrable (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    (t : Time) (e : ℝ) (i : ℤ) : Integrable (anchorBond N t e i) P :=
  (height_integrable hs hc hi t e (i+1)).sub (height_integrable hs hc hi t e i)

lemma grad_line (e : ℝ) (i : ℤ) : grad (line e) i = e := by
  simp only [grad, line]; push_cast; ring

lemma moment_zero (hc : Clocks P N) (e : ℝ) : moment P N e 0 = 0 := by
  unfold moment
  rw [integral_congr_ae (g := fun _ => (0:ℝ)) ?_, integral_zero]
  filter_upwards [search_event hc] with ω hω
  change |grad (flowOf (N ω) (line e) 0) 0 - e| = 0
  rw [flow_start hω.1, grad_line, sub_self, abs_zero]

/-- The moment is subadditive in the age. -/
lemma moment_subadd (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P) (e : ℝ)
    (s r : Time) : moment P N e (s + r) ≤ moment P N e s + moment P N e r := by
  have hA := agePair_measurable hp hc s e
  have : IsProbabilityMeasure (P.map (agePair N s e)) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  obtain ⟨hint, hanti⟩ := anchorContraction_of hp Ω P N hc (P.map (agePair N s e))
    (agePair_stationary hp hs hc hi s e)
  have hJ : Measurable (fun z : Ω × Ω => (agePair N s e z.1, z.2)) :=
    (hA.comp measurable_fst).prodMk measurable_snd
  have hprod : (P.map (agePair N s e)).prod P =
      (P.prod P).map (fun z : Ω × Ω => (agePair N s e z.1, z.2)) := by
    have k := Measure.map_prod_map P P hA measurable_id
    rw [Measure.map_id] at k
    exact k
  let D := fun (t : Time) (z : Ω × Ω) =>
    |grad (flowOf (N z.2) (flowOf (N z.1) (line e) s) t) 0 - grad (flowOf (N z.2) (line e) t) 0|
  have hD (t : Time) : Integrable (D t) (P.prod P) := by
    have k := hint t
    rw [hprod] at k
    exact (integrable_map_measure k.1 hJ.aemeasurable).1 k
  have hDle : ∫ z, D r z ∂P.prod P ≤ ∫ z, D 0 z ∂P.prod P := by
    have k := hanti (zero_le : (0:Time) ≤ r)
    have k0 := (hint 0).1
    have kr := (hint r).1
    rw [hprod] at k0 kr
    simp only [hprod] at k
    rw [integral_map hJ.aemeasurable kr, integral_map hJ.aemeasurable k0] at k
    exact k
  have g1 := Measure.quasiMeasurePreserving_fst (μ := P) (ν := P) |>.ae (search_event hc)
  have g2 := Measure.quasiMeasurePreserving_snd (μ := P) (ν := P) |>.ae (search_event hc)
  have hD0 : ∫ z, D 0 z ∂P.prod P = moment P N e s := by
    have k : ∫ z : Ω × Ω, |anchorBond N s e 0 z.1 - e| ∂P.prod P = moment P N e s := by
      rw [integral_fun_fst (fun ω => |anchorBond N s e 0 ω - e|)]; simp [moment]
    rw [← k]
    refine integral_congr_ae ?_
    filter_upwards [g2] with z hz
    simp only [D]
    rw [flow_start hz.1, flow_start hz.1, grad_line]
    rfl
  let F : Profile ℝ × Counts → ℝ := fun z => |grad (flowOf z.2 z.1 r) 0 - e|
  have hF : Measurable F := continuous_abs.measurable.comp
    (((flowAt_measurable hp r (0+1)).sub (flowAt_measurable hp r 0)).sub_const e)
  have hcut := (cut_law hp hc (line e) s).comp hF
  have e1 : (fun ω => |anchorBond N (s + r) e 0 ω - e|) =ᵐ[P]
      F ∘ (fun ω => (flowOf (N ω) (line e) s, later s (N ω))) := by
    filter_upwards [search_event hc] with ω hω
    change |grad (flowOf (N ω) (line e) (s + r)) 0 - e| = _
    rw [flow_cut hp hω.1]
    rfl
  have i1 : Integrable (F ∘ fun z : Ω × Ω => (flowOf (N z.1) (line e) s, N z.2)) (P.prod P) :=
    hcut.integrable_iff.1 ((((bond_integrable hs hc hi (s + r) e 0).sub
      (integrable_const e)).abs).congr e1)
  have i2 : Integrable (fun z : Ω × Ω => |anchorBond N r e 0 z.2 - e|) (P.prod P) :=
    ((bond_integrable hs hc hi r e 0).sub (integrable_const e)).abs.comp_snd P
  calc moment P N e (s + r)
      = ∫ z : Ω × Ω, F (flowOf (N z.1) (line e) s, N z.2) ∂P.prod P :=
        (integral_congr_ae e1).trans hcut.integral_eq
    _ ≤ ∫ z : Ω × Ω, (D r z + |anchorBond N r e 0 z.2 - e|) ∂P.prod P :=
        integral_mono i1 ((hD r).add i2) fun z => abs_sub_le _ _ _
    _ = ∫ z, D r z ∂P.prod P + moment P N e r := by
        rw [integral_add (hD r) i2, integral_fun_snd (fun ω => |anchorBond N r e 0 ω - e|)]
        simp [moment]
    _ ≤ _ := by rw [← hD0]; exact add_le_add hDle le_rfl

lemma gain_measurable : Measurable gain := by unfold gain; fun_prop

/-- Half the two one-sided parts of the adjacent gradients, plus one, is at most the gain. -/
lemma parts_le_gain (h : Profile ℝ) :
    max (h 1 - h 0) 0 + max (h (-1) - h 0) 0 ≤ 2 * gain h - 2 := by
  have h0 := le_max_left (h 0 + 1) (max (h (-1) + 1) (h 1 + 1))
  have h1 := (le_max_left (h (-1) + 1) (h 1 + 1)).trans (le_max_right (h 0 + 1) _)
  have h2 := (le_max_right (h (-1) + 1) (h 1 + 1)).trans (le_max_right (h 0 + 1) _)
  unfold gain
  have k1 := max_le (a := h 1 - h 0) (b := 0)
    (c := max (h 0 + 1) (max (h (-1) + 1) (h 1 + 1)) - h 0 - 1) (by linarith) (by linarith)
  have k2 := max_le (a := h (-1) - h 0) (b := 0)
    (c := max (h 0 + 1) (max (h (-1) + 1) (h 1 + 1)) - h 0 - 1) (by linarith) (by linarith)
  linarith

/-- The mean gain at age t. -/
def meanGain (P : Measure Ω) (N : Ω → Counts) (e : ℝ) (t : Time) : ℝ :=
  ∫ ω, gain (flowOf (N ω) (line e) t) ∂P

lemma gain_integrable (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    (t : Time) (e : ℝ) : Integrable (fun ω => gain (flowOf (N ω) (line e) t)) P := by
  have k (i : ℤ) := height_integrable hs hc hi t e i
  exact (((k 0).add (integrable_const 1)).sup (((k (-1)).add (integrable_const 1)).sup
    ((k 1).add (integrable_const 1)))).sub (k 0)

/-- E|w_t^e(0) - e| ≤ 2 E q_0 - 2 + |e|. -/
lemma moment_le_gain (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    (t : Time) (e : ℝ) : moment P N e t ≤ 2 * meanGain P N e t - 2 + |e| := by
  have b0 := bond_integrable hs hc hi t e 0
  have b1 := bond_integrable hs hc hi t e (-1)
  have q0 : Integrable (fun ω => max (anchorBond N t e 0 ω) 0) P := b0.pos_part
  have q0' : Integrable (fun ω => max (-anchorBond N t e 0 ω) 0) P := b0.neg.pos_part
  have q1' : Integrable (fun ω => max (-anchorBond N t e (-1) ω) 0) P := b1.neg.pos_part
  have htr : ∫ ω, max (-anchorBond N t e (-1) ω) 0 ∂P = ∫ ω, max (-anchorBond N t e 0 ω) 0 ∂P := by
    have hg : Measurable (fun v : ℤ → ℝ × ℝ => max (-(v 0).1) 0) := by fun_prop
    have k := ((ageField_law hp hc t e (-1)).comp hg).integral_eq
    have e1 : (fun ω => max (-anchorBond N t e (-1) ω) 0) =
        (fun v : ℤ → ℝ × ℝ => max (-(v 0).1) 0) ∘
        (fun ω => shift (-1) (ageField t e (N ω))) := by
      funext ω
      simp only [Function.comp_apply, shift, zero_add]
      rfl
    rw [e1]
    exact k
  have habs : ∫ ω, |anchorBond N t e 0 ω| ∂P ≤ 2 * meanGain P N e t - 2 := by
    have ig := gain_integrable hs hc hi t e
    calc ∫ ω, |anchorBond N t e 0 ω| ∂P
        = ∫ ω, max (anchorBond N t e 0 ω) 0 ∂P + ∫ ω, max (-anchorBond N t e (-1) ω) 0 ∂P := by
          rw [htr, ← integral_add q0 q0']
          exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
            (max_zero_add_max_neg_zero_eq_abs_self _).symm)
      _ = ∫ ω, (max (anchorBond N t e 0 ω) 0 + max (-anchorBond N t e (-1) ω) 0) ∂P :=
          (integral_add q0 q1').symm
      _ ≤ ∫ ω, (2 * gain (flowOf (N ω) (line e) t) - 2) ∂P := by
          refine integral_mono (q0.add q1') ((ig.const_mul 2).sub (integrable_const 2)) fun ω => ?_
          have k := parts_le_gain (flowOf (N ω) (line e) t)
          have e2 : -anchorBond N t e (-1) ω =
              flowOf (N ω) (line e) t (-1) - flowOf (N ω) (line e) t 0 := by
            change -(flowOf (N ω) (line e) t (-1 + 1) - flowOf (N ω) (line e) t (-1)) = _
            norm_num
          change max (flowOf (N ω) (line e) t (0+1) - flowOf (N ω) (line e) t 0) 0 +
            max (-anchorBond N t e (-1) ω) 0 ≤ _
          rw [e2, zero_add]
          exact k
      _ = 2 * meanGain P N e t - 2 := by
          rw [integral_sub (ig.const_mul 2) (integrable_const 2), integral_const_mul]
          simp [meanGain]
  have h2 : moment P N e t ≤ ∫ ω, |anchorBond N t e 0 ω| ∂P + |e| := by
    calc moment P N e t ≤ ∫ ω, (|anchorBond N t e 0 ω| + |e|) ∂P :=
          integral_mono (b0.sub (integrable_const e)).abs (b0.abs.add (integrable_const _))
            fun ω => abs_sub _ _
      _ = _ := by rw [integral_add b0.abs (integrable_const _)]; simp
  linarith

/-- The chance of a ring at the origin by time r. -/
lemma ring_chance (hc : Clocks P N) (r : Time) :
    P.real {ω | 0 < N ω 0 r} = 1 - Real.exp (-r) := by
  have hl := hc.2.2.2.2 0 0 r zero_le
  have hm : MeasurableSet {ω | N ω 0 r = 0} :=
    (hc.1.eval.eval : Measurable fun ω => N ω 0 r) (measurableSet_singleton 0)
  have e0 : P.real {ω | N ω 0 r = 0} = Real.exp (-r) := by
    have k : P.real {ω | N ω 0 r = 0} = P.real ((fun ω => N ω 0 r - N ω 0 0) ⁻¹' {0}) := by
      refine measureReal_congr ?_
      filter_upwards [hc.2.1] with ω hω
      change N ω 0 r = 0 ↔ N ω 0 r - N ω 0 0 = 0
      rw [(hω 0).1, Nat.sub_zero]
    rw [k, measureReal_def, ← Measure.map_apply_of_aemeasurable hl.aemeasurable
      (measurableSet_singleton 0), hl.map_eq, ← measureReal_def, poissonMeasure_real_singleton]
    simp
  have e1 : {ω | 0 < N ω 0 r} = {ω | N ω 0 r = 0}ᶜ := by
    ext ω; simp [Nat.pos_iff_ne_zero]
  rw [e1, probReal_compl_eq_one_sub hm, e0]

/-- The mean gain at age s times the chance of a ring in the next r is at most the increment. -/
lemma gain_increment (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    (e : ℝ) (s r : Time) :
    meanGain P N e s * (1 - Real.exp (-r)) ≤ height P N e (s + r) - height P N e s := by
  have hset : MeasurableSet {ω | 0 < N ω 0 r} :=
    (hc.1.eval.eval : Measurable fun ω => N ω 0 r) measurableSet_Ioi
  let F : Profile ℝ × Counts → ℝ := fun z => flowOf z.2 z.1 r 0
  have hcut := (cut_law hp hc (line e) s).comp (flowAt_measurable hp r 0)
  have e1 : (fun ω => flowOf (N ω) (line e) (s + r) 0) =ᵐ[P]
      F ∘ (fun ω => (flowOf (N ω) (line e) s, later s (N ω))) := by
    filter_upwards [search_event hc] with ω hω
    rw [flow_cut hp hω.1]
    rfl
  have i1 : Integrable (fun z : Ω × Ω => flowOf (N z.2) (flowOf (N z.1) (line e) s) r 0)
      (P.prod P) := hcut.integrable_iff.1 ((height_integrable hs hc hi (s + r) e 0).congr e1)
  have i2 : Integrable (fun z : Ω × Ω => flowOf (N z.1) (line e) s 0) (P.prod P) :=
    (height_integrable hs hc hi s e 0).comp_fst P
  have i3 : Integrable (fun z : Ω × Ω => gain (flowOf (N z.1) (line e) s) *
      {ω | 0 < N ω 0 r}.indicator (fun _ => (1:ℝ)) z.2) (P.prod P) :=
    (gain_integrable hs hc hi s e).mul_prod ((integrable_const 1).indicator hset)
  have g2 := Measure.quasiMeasurePreserving_snd (μ := P) (ν := P) |>.ae (search_event hc)
  have key : ∫ z : Ω × Ω, gain (flowOf (N z.1) (line e) s) *
        {ω | 0 < N ω 0 r}.indicator (fun _ => (1:ℝ)) z.2 ∂P.prod P ≤
      ∫ z : Ω × Ω, (flowOf (N z.2) (flowOf (N z.1) (line e) s) r 0 -
        flowOf (N z.1) (line e) s 0) ∂P.prod P := by
    refine integral_mono_ae i3 (i1.sub i2) ?_
    filter_upwards [g2] with z hz
    by_cases h : 0 < N z.2 0 r
    · rw [indicator_of_mem (show z.2 ∈ {ω | 0 < N ω 0 r} from h), mul_one]
      exact gain_le hp hz.1 _ h
    · rw [indicator_of_notMem (show z.2 ∉ {ω | 0 < N ω 0 r} from h), mul_zero]
      exact sub_nonneg.2 (flow_ge hp hz.1 _ r 0)
  rw [integral_prod_mul (fun ω => gain (flowOf (N ω) (line e) s))
      ({ω | 0 < N ω 0 r}.indicator fun _ => (1:ℝ)), integral_sub i1 i2,
      integral_indicator_const _ hset,
      ring_chance hc,
    smul_eq_mul, mul_one, integral_fun_fst (fun ω => flowOf (N ω) (line e) s 0)] at key
  have h1 : height P N e (s + r) =
      ∫ z : Ω × Ω, flowOf (N z.2) (flowOf (N z.1) (line e) s) r 0 ∂P.prod P :=
    (integral_congr_ae e1).trans hcut.integral_eq
  rw [h1]
  simpa [meanGain, height] using key

/-- The bound on a grid of n steps of length δ. -/
lemma grid_bound (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    (e : ℝ) (δ : Time) (m : ℕ) :
    (1 - Real.exp (-δ)) * ((m - 1) * moment P N e (m * δ)) ≤
      4 * height P N e (m * δ) + 2 * (m * (1 - Real.exp (-δ))) * |e| := by
  set p := 1 - Real.exp (-(δ:ℝ))
  have hp0 : 0 ≤ p := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 δ.2))
  let f : ℕ → ℝ := fun k => moment P N e (k * δ)
  have f0 : f 0 = 0 := by simp only [f, Nat.cast_zero, zero_mul]; exact moment_zero hc e
  have hsub : ∀ k ∈ Finset.range m, f m ≤ f (k + 1) + f (m - 1 - k) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    have h := moment_subadd hp hs hc hi e ((k + 1 : ℕ) * δ) ((m - 1 - k : ℕ) * δ)
    rwa [← add_mul, ← Nat.cast_add, show k + 1 + (m - 1 - k) = m by omega] at h
  have h1 : m * f m ≤ 2 * ∑ k ∈ Finset.range m, f k + f m := by
    have k1 := Finset.sum_le_sum hsub
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_range_reflect] at k1
    have k2 := (Finset.sum_range_succ f m).symm.trans (Finset.sum_range_succ' f m)
    linarith
  have h2 : p * ∑ k ∈ Finset.range m, f k ≤ 2 * height P N e (m * δ) + m * p * |e| := by
    have k1 : ∀ k ∈ Finset.range m, p * f k ≤
        2 * (height P N e ((k + 1 : ℕ) * δ) - height P N e (k * δ)) + p * |e| := fun k _ => by
      have a := mul_le_mul_of_nonneg_left (moment_le_gain hp hs hc hi (k * δ) e) hp0
      have b := gain_increment hp hs hc hi e (k * δ) δ
      rw [show (k * δ + δ : Time) = (k + 1 : ℕ) * δ by push_cast; ring] at b
      change meanGain P N e (k * δ) * p ≤ _ at b
      change p * f k ≤ _ at a
      linarith
    have k2 := Finset.sum_le_sum k1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub (fun k : ℕ => height P N e (k * δ)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_zero, zero_mul, height_zero hc] at k2
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hp0
  change p * ((m - 1) * f m) ≤ _
  linarith

/-- **The gradient moment bound of E2**, from the path and score maxima of U2 and the
speed of E1. -/
theorem anchorBondMoment_of (hp : PathMaxima) (hs : ScoreMaxima) (hg : AnchorSpeedShape.{u}) :
    AnchorBondMoment.{u} := by
  intro Ω _ P _ N hc t e
  obtain ⟨g, hg⟩ := hg
  obtain ⟨rfl, hi, hm, -, -, -, -, hlow⟩ := hg Ω P N hc
  refine ⟨bond_integrable hs hc hi t e 0, ?_⟩
  change moment P N e t ≤ _
  set C := 4 * anchorSpeed P N e + 2 * |e|
  have hC : 0 ≤ C := by have := hlow e; have := abs_nonneg e; simp only [C]; linarith
  rcases eq_or_ne t 0 with rfl | ht
  · rw [moment_zero hc]; exact hC
  have ht0 : (0:ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  have key (m : ℕ) (hm1 : 1 ≤ m) : (m - 1) * moment P N e t ≤ (m + t) * C := by
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
    have hb := grid_bound hp hs hc hi e (t / m) m
    rw [mul_div_cancel₀ t (by exact_mod_cast hm0.ne' : (m : Time) ≠ 0), height_mean hs hc] at hb
    have hx : ((t / m : Time) : ℝ) = t / m := by push_cast; rfl
    rw [hx] at hb
    set p := 1 - Real.exp (-((t:ℝ) / m))
    have p1 : p ≤ t / m := by have := Real.add_one_le_exp (-((t:ℝ) / m)); simp only [p]; linarith
    have p2 : t / (m + t) ≤ p := by
      have a := Real.add_one_le_exp ((t:ℝ) / m)
      have b : Real.exp (-((t:ℝ) / m)) ≤ m / (m + t) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
        calc ((m:ℝ) + t) / m = t / m + 1 := by field_simp; ring
          _ ≤ _ := a
      have c : (t:ℝ) / (m + t) = 1 - m / (m + t) := by field_simp; ring
      simp only [p]; linarith
    have hM : 0 ≤ (m - 1) * moment P N e t :=
      mul_nonneg (by have : (1:ℝ) ≤ m := by exact_mod_cast hm1
                     linarith) (integral_nonneg fun _ => abs_nonneg _)
    have a1 := (mul_le_mul_of_nonneg_right p2 hM).trans hb
    have a2 : m * p ≤ t := by
      calc m * p ≤ m * (t / m) := mul_le_mul_of_nonneg_left p1 hm0.le
        _ = t := by field_simp
    have a3 := mul_le_mul_of_nonneg_right a2 (abs_nonneg e)
    have a4 := hm t e
    have a5 : t / (m + t) * ((m - 1) * moment P N e t) ≤ t * C := by simp only [C]; linarith
    have a6 : t * ((m - 1) * moment P N e t) ≤ t * ((m + t) * C) := by
      have hpos : (0:ℝ) < m + t := by positivity
      calc t * ((m - 1) * moment P N e t)
          = (m + t) * (t / (m + t) * ((m - 1) * moment P N e t)) := by field_simp
        _ ≤ (m + t) * (t * C) := mul_le_mul_of_nonneg_left a5 hpos.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left a6 ht0
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := exists_nat_gt ((moment P N e t + t * C) / (moment P N e t - C))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have : 0 ≤ t * C := mul_nonneg ht0.le hC
      rw [Nat.cast_zero, zero_mul] at hm
      linarith
    · exact h
  have := key m hm1
  linarith

end TetrominoDeposition.Sh.Equilibrium
