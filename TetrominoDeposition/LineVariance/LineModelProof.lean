/-
Le Chen. T:line-variance: proof of `LineModel`. The path formula gives the height
as a maximum, the depth of the backward search bounds its moments, and the law of the inputs
gives the law of the heights. Book, Chapters 13 and 5. The proofs for the single cell in
Cell/FlatScore.lean, Cell/Depth.lean and Cell/Translations.lean are the models for the general
marks here.
-/
module

public import TetrominoDeposition.LineVariance.LineVarianceTarget
public import TetrominoDeposition.Graphical.Construction
public import TetrominoDeposition.Cell.DepthClosure
public import TetrominoDeposition.Cell.IncomingTilt
public import TetrominoDeposition.Cell.SpatialLaw

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.LineVariance

open Graphical

/-! ### One realization -/

section Paths

variable {n : Counts}

lemma height_max (hn : good n) (b : Marks) (t : Time) (x : ℤ) :
    IsGreatest ((fun p : List ℤ × ℤ × ℤ => p.2.2) '' routes n b 0 t x) (lineHeight n b t x) := by
  simpa only [Pi.zero_apply, Nat.cast_zero, zero_add] using!
    (path_formula hn b 0 t bot_le x).2.1 (0 : Profile ℕ)

lemma height_real (hn : good n) (b : Marks) (t : Time) (x : ℤ) :
    (lineHeight n b t x : ℝ) = flow Cell.realStep n b 0 (fun _ => 0) t x := by
  have hi := height_max hn b t x
  have hr := Cell.profile_max (b := b) (s := 0) (t := t) (y := x) hn (fun _ => 0)
  apply le_antisymm
  · obtain ⟨p, hp, he⟩ := hi.1
    have h := hr.2 (mem_image_of_mem (Cell.offer (fun _ => 0)) hp)
    simp only at he
    simpa only [Cell.offer, zero_add, he, Int.cast_natCast] using h
  · obtain ⟨p, hp, he⟩ := hr.1
    have h := hi.2 (mem_image_of_mem (fun p : List ℤ × ℤ × ℤ => p.2.2) hp)
    rw [← he]
    simp only [Cell.offer, zero_add]
    exact_mod_cast h

theorem height_paths (hn : good n) (b : Marks) : HeightPaths n b where
  start x := congrFun (((flow_evolves reads_raise hn b).1 0 0).1.1 0 le_rfl) x
  greatest t x := by
    obtain ⟨⟨⟨cs, y, q⟩, hp, he⟩, hu⟩ := height_max hn b t x
    simp only at he
    subst he
    refine ⟨⟨y, (Cell.passage_coe hn bot_le).2 ⟨⟨cs, hp⟩, ?_⟩⟩, ?_⟩
    · rintro r ⟨ds, hr⟩
      exact hu ⟨(ds, y, r), hr, rfl⟩
    · rintro r ⟨z, hr⟩
      obtain ⟨ds, h⟩ := ((Cell.passage_coe hn bot_le).1 hr).1
      exact hu ⟨(ds, z, r), h, rfl⟩
  score t x := by
    rw [height_real hn]
    simpa only [zero_mul, sub_zero] using! Cell.affine_height hn b t x 0
  columns t x :=
    ((flow_answer reads_deposit hn b 0 (fun _ => ∅) t x).top.flow_eq reads_raise hn.1)

end Paths

/-! ### Measurability and the law -/

lemma stopped_meas (t : Time) : Measurable fun p : Counts × Marks => stopped p.1 p.2 t := by
  refine (Measurable.of_eval fun i => Measurable.of_eval fun u =>
    ((measurable_pi_apply (min u t)).comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (Measurable.of_eval fun j => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.eval.eval)
    measurable_snd.eval measurable_const

lemma height_meas (t : Time) (x : ℤ) :
    Measurable fun p : Counts × Marks => lineHeight p.1 p.2 t x := by
  obtain ⟨read, hm, he⟩ := flow_causal reads_raise 0 t x
  have : (fun p : Counts × Marks => lineHeight p.1 p.2 t x) =
      fun p => read (stopped p.1 p.2 t, 0) := funext fun p => he p.1 p.2 0
  rw [this]
  exact hm.comp ((stopped_meas t).prodMk measurable_const)

lemma heights_meas :
    Measurable fun (p : Counts × Marks) (t : Time) (x : ℤ) => lineHeight p.1 p.2 t x :=
  measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun x => height_meas t x

section Law

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {N : Ω → Counts}
  {B : Ω → Marks} {N' : Ω' → Counts} {B' : Ω' → Marks} {μ : Measure Mark}

/-- The law of the mark determines the joint law of the clocks and marks. -/
lemma inputs_law (h : Inputs μ P N B) (h' : Inputs μ P' N' B') :
    IdentDistrib (fun ω => (N ω, B ω)) (fun ω => (N' ω, B' ω)) P P' := by
  obtain ⟨hN, hB, hNB, hBi, hBl⟩ := h
  obtain ⟨hM, hD, hMD, hDi, hDl⟩ := h'
  have c : IdentDistrib N N' P P' := Cell.independent_family hN.2.2.1 hM.2.2.1
    (fun _ => hN.1.eval) (fun _ => hM.1.eval) fun i => Cell.site_law hN hM i i
  have b : IdentDistrib B B' P P' := Cell.independent_family hBi hDi
    (fun _ => hB.eval) (fun _ => hD.eval) fun i => (hBl i).map_eq.trans (hDl i).map_eq.symm
  refine ⟨(hN.1.prodMk hB).aemeasurable, (hM.1.prodMk hD).aemeasurable, ?_⟩
  rw [hNB.map_prod_eq_prod_map_map hN.1.aemeasurable hB.aemeasurable,
    hMD.map_prod_eq_prod_map_map hM.1.aemeasurable hD.aemeasurable, c.map_eq, b.map_eq]

lemma height_shift {n : Counts} (hn : good n) (b : Marks) (d : ℤ) (t : Time) (x : ℤ) :
    lineHeight (shift d n) (shiftMarks d b) t x = lineHeight n b t (x + d) :=
  congrFun ((flow_evolves reads_raise hn b).2.2.1 d 0 0 t) x

lemma heights_law (h : Inputs μ P N B) (h' : Inputs μ P' N' B') (d : ℤ) :
    IdentDistrib (fun ω (t : Time) (x : ℤ) => lineHeight (N ω) (B ω) t (x + d))
      (fun ω (t : Time) (x : ℤ) => lineHeight (N' ω) (B' ω) t x) P P' := by
  have l := ((Cell.catalogue_input_shift h d).trans (inputs_law h h')).comp heights_meas
  refine (IdentDistrib.of_ae_eq ?_ ?_).trans l
  · exact (measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun x =>
      (height_meas t (x + d)).comp (h.1.1.prodMk h.2.1)).aemeasurable
  · filter_upwards [(depth_and_good h.1).2] with ω hω
    funext t x
    exact (height_shift hω (B ω) d t x).symm

end Law

/-! ### Moments -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- The number of steps in the backward search from (x,t). -/
def depth (N : Ω → Counts) (t : Time) (x : ℤ) (ω : Ω) : ℕ :=
  Cell.extent (Cell.seek .output (N ω) Cell.outputs Cell.inputs 0 t x)

lemma height_depth {n : Counts} (hn : good n) (hd : Cell.exactDepth n) (b : Marks) (t : Time)
    (x : ℤ) : lineHeight n b t x ≤
      4 * Cell.extent (Cell.seek .output n Cell.outputs Cell.inputs 0 t x) := by
  refine (path_formula hn b 0 t bot_le x).2.2 _ fun c => ?_
  have := (hd .output Cell.outputs Cell.inputs 0 t bot_le x _).1 ((chain_series _ _ _ _ _).1 c)
  omega

lemma height_tail (h : Inputs μ P N B) (t : Time) (x : ℤ) (k : ℕ) :
    P.real {ω | 4 * k ≤ lineHeight (N ω) (B ω) t x} ≤ (24 * (t : ℝ)) ^ k / k.factorial := by
  obtain ⟨hd, hg⟩ := depth_and_good (N := N) (P := P) h.1
  cases k with
  | zero => simp
  | succ k =>
    have hk := (hd 0 t bot_le x (k + 1) (Nat.succ_pos _)).2
    simp only [NNReal.coe_zero, sub_zero] at hk
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hk
    filter_upwards [hg] with ω hω
    intro he
    change 4 * (k + 1) ≤ lineHeight (N ω) (B ω) t x at he
    by_contra hx
    have : lineHeight (N ω) (B ω) t x ≤ 4 * k := (path_formula hω (B ω) 0 t bot_le x).2.2 k hx
    omega

lemma depth_exp (h : Clocks P N) (t : Time) (x : ℤ) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * depth N t x ω)) P ∧
      (∫ ω, Real.exp (θ * depth N t x ω) ∂P) ≤ Real.exp (Real.exp θ * (24 * t)) := by
  have d := ((Cell.twoSearches.2 Ω P N h).1 .output Cell.outputs Cell.inputs 0 t bot_le x).2.2.2.2 θ
  have c : ((Cell.outputs.card : ℝ) * Cell.inputs.card * ((t : ℝ) - (0 : Time))) = 24 * t := by
    rw [show Cell.outputs.card = 4 by decide, show Cell.inputs.card = 6 by decide]
    norm_num
  rw [c] at d
  exact d

theorem height_moments (h : Inputs μ P N B) (t : Time) (x : ℤ) : HeightMoments P N B t x := by
  have m : Measurable fun ω => lineHeight (N ω) (B ω) t x :=
    (height_meas t x).comp (h.1.1.prodMk h.2.1)
  have mr : Measurable fun ω => (lineHeight (N ω) (B ω) t x : ℝ) :=
    measurable_from_top.comp m
  have le : ∀ᵐ ω ∂P, (lineHeight (N ω) (B ω) t x : ℝ) ≤ 4 * depth N t x ω := by
    filter_upwards [Cell.search_event h.1] with ω hω
    exact_mod_cast height_depth hω.1 hω.2 (B ω) t x
  have bound (θ η : ℝ) (h0 : 0 ≤ η) (hη : θ ≤ η) :
      ∀ᵐ ω ∂P, Real.exp (θ * lineHeight (N ω) (B ω) t x) ≤ Real.exp (4 * η * depth N t x ω) := by
    filter_upwards [le] with ω hω
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) (lineHeight (N ω) (B ω) t x))
    have b := mul_le_mul_of_nonneg_left hω h0
    linarith
  have int (θ : ℝ) : Integrable (fun ω => Real.exp (θ * lineHeight (N ω) (B ω) t x)) P := by
    refine (depth_exp h.1 t x (4 * |θ|)).1.mono'
      (Real.measurable_exp.comp (mr.const_mul θ)).aestronglyMeasurable ?_
    filter_upwards [bound θ |θ| (abs_nonneg θ) (le_abs_self θ)] with ω hω
    rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨m, height_tail h t x, int, fun θ h0 => ?_, fun p hp => ?_⟩
  · exact (integral_mono_ae (int θ) (depth_exp h.1 t x (4 * θ)).1 (bound θ θ h0 le_rfl)).trans
      (depth_exp h.1 t x (4 * θ)).2
  · lift p to NNReal using hp
    refine memLp_of_mem_interior_integrableExpSet ?_ p
    have : integrableExpSet (fun ω => (lineHeight (N ω) (B ω) t x : ℝ)) P = univ :=
      eq_univ_of_forall int
    rw [this, interior_univ]
    exact mem_univ _

/-! ### Two sites -/

lemma site_law (h : Inputs μ P N B) (t : Time) (x : ℤ) :
    IdentDistrib (fun ω => (lineHeight (N ω) (B ω) t x : ℝ))
      (fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ)) P P := by
  have := (heights_law h h x).comp (u := fun H : Time → ℤ → ℕ => (H t 0 : ℝ))
    (measurable_from_top.comp ((measurable_pi_apply 0).comp (measurable_pi_apply t)))
  simpa only [Function.comp_def, zero_add] using this

theorem height_pairs (h : Inputs μ P N B) (t : Time) (x y : ℤ) : HeightPairs P N B t x y := by
  have hx := site_law h t x
  have hy := site_law h t y
  refine ⟨hx.integral_eq.trans hy.integral_eq.symm, hx.variance_eq, ?_⟩
  set X := fun ω => (lineHeight (N ω) (B ω) t x : ℝ)
  set Y := fun ω => (lineHeight (N ω) (B ω) t y : ℝ)
  set m := ∫ ω, (lineHeight (N ω) (B ω) t 0 : ℝ) ∂P
  have LX : MemLp X 2 P := (height_moments h t x).power 2 (by simp)
  have LY : MemLp Y 2 P := (height_moments h t y).power 2 (by simp)
  have vX : ∫ ω, (X ω - m) ^ 2 ∂P = lineVariance P N B t := by
    rw [show m = ∫ ω, X ω ∂P from hx.integral_eq.symm,
      ← variance_eq_integral LX.aestronglyMeasurable.aemeasurable]
    exact hx.variance_eq
  have vY : ∫ ω, (Y ω - m) ^ 2 ∂P = lineVariance P N B t := by
    rw [show m = ∫ ω, Y ω ∂P from hy.integral_eq.symm,
      ← variance_eq_integral LY.aestronglyMeasurable.aemeasurable]
    exact hy.variance_eq
  have iX : Integrable (fun ω => (X ω - m) ^ 2) P := (LX.sub (memLp_const m)).integrable_sq
  have iY : Integrable (fun ω => (Y ω - m) ^ 2) P := (LY.sub (memLp_const m)).integrable_sq
  calc ∫ ω, (X ω - Y ω) ^ 2 ∂P ≤ ∫ ω, (2 * (X ω - m) ^ 2 + 2 * (Y ω - m) ^ 2) ∂P := by
        refine integral_mono (LX.sub LY).integrable_sq ((iX.const_mul 2).add (iY.const_mul 2))
          fun ω => ?_
        simp only
        nlinarith [sq_nonneg (X ω - m + (Y ω - m))]
    _ = 4 * lineVariance P N B t := by
        rw [integral_add (iX.const_mul 2) (iY.const_mul 2), integral_const_mul, integral_const_mul,
          vX, vY]
        ring

end Moments

/-! ### The two parameters -/

theorem jar_parameters (μ : Measure Mark) [IsProbabilityMeasure μ] : JarParameters μ := by
  have pos (A : Set Mark) : 0 < μ A ↔ ∃ g ∈ A, 0 < μ.real {g} := by
    rw [pos_iff_ne_zero, Ne, measure_null_iff_singleton A.to_countable]
    push Not
    refine exists_congr fun g => and_congr_right fun _ => ?_
    rw [measureReal_nonneg.lt_iff_ne', measureReal_ne_zero_iff]
  have fin : {p : ℝ | 0 < p ∧ ∃ g : Mark, μ.real {g} = p}.Finite :=
    (finite_range fun g : Mark => μ.real {g}).subset fun p hp => hp.2
  have ne : {p : ℝ | 0 < p ∧ ∃ g : Mark, μ.real {g} = p}.Nonempty := by
    obtain ⟨g, _, hg⟩ := (pos univ).1 (by simp)
    exact ⟨_, hg, g, rfl⟩
  have least : IsLeast {p | 0 < p ∧ ∃ g : Mark, μ.real {g} = p} (leastMass μ) :=
    ⟨ne.csInf_mem fin, fun p hp => csInf_le fin.bddBelow hp⟩
  have two : 0 < μ {g | g.2 = true} ↔ ∃ g : Mark, g.2 = true ∧ 0 < μ.real {g} := pos _
  refine ⟨least, ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := least.1.2
    rw [← hg]
    exact measureReal_le_one
  · rw [← two, logPower]
    split_ifs with h <;> simp [h]
  · have : logPower μ = 1 ↔ ¬0 < μ {g | g.2 = true} := by
      rw [logPower]
      split_ifs with h <;> simp [h]
    rw [this, two]
    push Not
    refine forall_congr' fun g => ?_
    cases g.2 <;> simp

/-! ### G0 -/

/-- **G0 of T:line-variance.** -/
theorem lineModel.{u} : LineModel.{u} :=
  ⟨fun _ hn b => height_paths hn b, fun μ _ => ⟨jar_parameters μ,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h h' d => heights_law h h' d,
    fun _ _ _ _ _ _ h => ⟨(depth_and_good h.1).2, height_moments h, height_pairs h⟩⟩⟩

/-- The first conjunct of the theorem. -/
theorem finiteSecondMoment.{u} : FiniteSecondMoment.{u} :=
  fun _ _ _ _ _ _ _ _ h t => (height_moments h t 0).power 2 (by simp)

end TetrominoDeposition.LineVariance
