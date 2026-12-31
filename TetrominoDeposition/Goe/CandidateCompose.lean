/-
Le Chen. T:goe-flat, step 8: the two halves of the composition at fixed sites. The
rewards at real cuts compose exactly, the middle site stays in a compact set, and both facts
pass to the limit on one box. Book, L:goe-compact, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Goe.CandidateExtract
import TetrominoDeposition.Goe.CandidateRewards
import TetrominoDeposition.Goe.CandidateStrip
import TetrominoDeposition.Goe.CandidateConfine
import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)

/-! ### Points of a box -/

lemma latticePoint_mem {n s t M η : ℝ} {i j : ℤ} (hs : |s| ≤ M) (ht : |t| ≤ M)
    (hi : |(i : ℝ) / n ^ (2 / 3 : ℝ)| ≤ M) (hj : |(j : ℝ) / n ^ (2 / 3 : ℝ)| ≤ M)
    (h : η ≤ t - s) : latticePoint n s t i j ∈ spaceTimeBox M η := by
  refine ⟨fun a => ?_, h⟩
  fin_cases a
  · exact hs
  · exact hi
  · exact ht
  · exact hj

/-- The point (s,x,t,y) of the box, for x, y in [-M,M]. -/
def boxPoint {s t M η : ℝ} (hs : |s| ≤ M) (ht : |t| ≤ M) (h : η ≤ t - s)
    (p : Icc (-M) M × Icc (-M) M) : spaceTimeBox M η :=
  ⟨![s, p.1, t, p.2], fun a => by
    fin_cases a
    · exact hs
    · exact abs_le.2 p.1.2
    · exact ht
    · exact abs_le.2 p.2.2, h⟩

lemma boxPoint_continuous {s t M η : ℝ} (hs : |s| ≤ M) (ht : |t| ≤ M) (h : η ≤ t - s) :
    Continuous (boxPoint hs ht h) := by
  refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
  fin_cases a
  · exact continuous_const
  · exact continuous_subtypeVal.comp continuous_fst
  · exact continuous_const
  · exact continuous_subtypeVal.comp continuous_snd

/-- A strict bound at every point of a compact space is an open condition. -/
lemma isOpen_all_lt {B W : Type*} [TopologicalSpace B] [TopologicalSpace W] [CompactSpace W]
    {f : B × W → ℝ} {g : B → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {b | ∀ w, f (b, w) < g b} := by
  have e : {b | ∀ w, f (b, w) < g b} = (Prod.fst '' {p : B × W | g p.1 ≤ f p})ᶜ := by
    ext b
    constructor
    · rintro h ⟨⟨b, w⟩, h', rfl⟩
      exact absurd (h w) (not_lt.2 h')
    · intro h w
      by_contra h'
      exact h ⟨(b, w), not_lt.1 h', rfl⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace _
    (isClosed_le (hg.comp continuous_fst) hf)).isOpen_compl

/-- Off the bad event a reward is attained and close to the field. -/
lemma near_field {X : AxisZ} {c n M η ε s t : ℝ} {i j : ℤ} (h : ¬ FarFromField X c n M η ε)
    (hb : latticePoint n s t i j ∈ spaceTimeBox M η) :
    IsGreatest (cutRewards X (n * s) (n * t) i j) (cutReward X (n * s) (n * t) i j) ∧
      |rescaledReward X c n s t i j - rescaledField X c n (latticePoint n s t i j)| ≤ ε := by
  by_contra h'
  refine h ⟨s, t, i, j, hb, ?_⟩
  rw [not_and_or, not_le] at h'
  exact h'

/-- A field on the box and two sites. -/
abbrev BoxSites (M η : ℝ) : Type := C(spaceTimeBox M η, ℝ) × (ℝ × ℝ)

/-! ### The two halves -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}
  {v : ℝ → ℝ} {c : ℝ} {n : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

lemma cutting_ae (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) :
    (μ.prod μ) {w | ¬ Shells.Cutting (wholeAxis N A w)} = 0 := by
  refine ae_iff.1 ?_
  filter_upwards [Shells.lineInput.2.2 α hα T μ N A hm] with w h
  exact (Shells.cuttingPlanarity _ h.1).1

/-- A path through w is a path: the field of a longer interval is at least the sum. -/
theorem field_super (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (hl : Tendsto n atTop atTop) (H : LatticeLimit μ N A c n P K) {s r t : ℝ} (h1 : s < r)
    (h2 : r < t) (x w y : ℝ) :
    ∀ᵐ ω ∂P, K ω s x r w + K ω r w t y ≤ K ω s x t y := by
  let O : Set (Fin 3 → ℝ) := {f | f 2 < f 0 + f 1}
  have hO : IsOpen O := isOpen_lt (by fun_prop) (by fun_prop)
  let σ (z : ℝ) (m : ℕ) : ℤ := scaledSite (n m) z
  have lim := rewards_limit hα hm H (ι := Fin 3) (s := ![s, r, s]) (t := ![r, t, t])
    (x := ![x, w, x]) (y := ![w, y, y])
    (a := fun m => ![σ x m, σ w m, σ x m]) (b := fun m => ![σ w m, σ y m, σ y m])
    (by intro i; fin_cases i; exacts [h1, h2, h1.trans h2])
    (by intro i; fin_cases i <;> exact floor_site hl _)
    (by intro i; fin_cases i <;> exact floor_site hl _)
  have op := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim.tendsto hO
  set M := |s| + |r| + |t| + |x| + |w| + |y| + 1 with hM
  have as := abs_nonneg s
  have ar := abs_nonneg r
  have at' := abs_nonneg t
  have ax := abs_nonneg x
  have aw := abs_nonneg w
  have ay := abs_nonneg y
  set η := min 1 (min (r - s) (t - r)) with hη
  have η1 : η ≤ 1 := min_le_left _ _
  have η2 : η ≤ r - s := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η ≤ t - r := (min_le_right _ _).trans (min_le_right _ _)
  have η0 : 0 < η := lt_min one_pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
  have far := H.close M η (by linarith) η0 η1 1 one_pos
  have bd (z : ℝ) : ∀ᶠ m in atTop, |(σ z m : ℝ) / n m ^ (2 / 3 : ℝ)| < |z| + 1 :=
    (floor_site hl z).abs.eventually_lt_const (by linarith)
  rw [ae_iff, ← nonpos_iff_eq_zero]
  have e : P {ω | ¬ K ω s x r w + K ω r w t y ≤ K ω s x t y} ≤
      P.map (fun ω i => K ω ((![s, r, s] : Fin 3 → ℝ) i) ((![x, w, x] : Fin 3 → ℝ) i)
        ((![r, t, t] : Fin 3 → ℝ) i) ((![w, y, y] : Fin 3 → ℝ) i)) O := by
    rw [Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hO.measurableSet]
    exact measure_mono fun ω hω => not_le.1 hω
  refine e.trans (op.trans ?_)
  refine (liminf_le_liminf ?_).trans far.liminf_eq.le
  filter_upwards [bd x, bd w, bd y, hl.eventually_gt_atTop 0] with m bx bw by' n0
  change Measure.map _ (μ.prod μ) O ≤ _
  rw [Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable m) hO.measurableSet]
  refine (measure_mono (t := {w | FarFromField (wholeAxis N A w) c (n m) M η 1} ∪
    {w | ¬ Shells.Cutting (wholeAxis N A w)}) fun z hz => ?_).trans
      ((measure_union_le _ _).trans (by rw [cutting_ae hα hm, add_zero]))
  by_contra hn
  obtain ⟨nf, hc⟩ := not_or.1 hn
  have hc := not_not.1 hc
  have g1 := (near_field nf
    (latticePoint_mem (i := σ x m) (j := σ w m) (s := s) (t := r) (by linarith)
    (by linarith) (by linarith) (by linarith) η2)).1
  have g2 := (near_field nf
    (latticePoint_mem (i := σ w m) (j := σ y m) (s := r) (t := t) (by linarith)
    (by linarith) (by linarith) (by linarith) η3)).1
  have g3 := (near_field nf
    (latticePoint_mem (i := σ x m) (j := σ y m) (s := s) (t := t) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith))).1
  have g := g3.2 (rewards_join hc g1.1 g2.1)
  refine absurd (show _ < _ from hz) (not_lt.2 ?_)
  change rescaledReward _ c (n m) s r (σ x m) (σ w m) +
    rescaledReward _ c (n m) r t (σ w m) (σ y m) ≤ rescaledReward _ c (n m) s t (σ x m) (σ y m)
  unfold rescaledReward
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg n0.le _)
  linarith

/-- A path to a later time crosses the middle time: no gap is left between the field of the
longer interval and the best sum. -/
theorem field_attained_gap (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hl : Tendsto n atTop atTop)
    (H : LatticeLimit μ N A (v 0) n P K) {s r t : ℝ} (h1 : s < r) (h2 : r < t) (x y B δ : ℝ)
    (hδ : 0 < δ) :
    P {ω | -B < K ω s x t y ∧ ∀ w, K ω s x r w + K ω r w t y + δ < K ω s x t y} = 0 := by
  obtain ⟨b₁, C₁, hb₁, hC₁, conf₁⟩ := rewards_confined hα hv hm hl h1
  obtain ⟨b₂, C₂, hb₂, hC₂, conf₂⟩ := rewards_confined hα hv hm hl h2
  suffices key : ∀ u : ℝ, 1 ≤ u →
      P {ω | -B < K ω s x t y ∧ ∀ w, K ω s x r w + K ω r w t y + δ < K ω s x t y} ≤
        ENNReal.ofReal ((C₁ + C₂ + 1) * Real.exp (-u)) by
    have l : Tendsto (fun u : ℝ => ENNReal.ofReal ((C₁ + C₂ + 1) * Real.exp (-u))) atTop
        (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C₁ + C₂ + 1))
      rw [mul_zero] at this
      simpa using ENNReal.tendsto_ofReal this
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto l ((eventually_ge_atTop 1).mono key))
  intro u hu
  obtain ⟨D₁, conf₁⟩ := conf₁ u hu
  obtain ⟨D₂, conf₂⟩ := conf₂ u hu
  let σ (z : ℝ) (m : ℕ) : ℤ := scaledSite (n m) z
  obtain ⟨G₁, G₁P, conf₁⟩ := conf₁ (σ x)
  obtain ⟨G₂, G₂P, conf₂⟩ := conf₂ (σ y)
  -- one box for all sites
  have as := abs_nonneg s
  have ar := abs_nonneg r
  have at' := abs_nonneg t
  have ax := abs_nonneg x
  have ay := abs_nonneg y
  set Q := (|D₁| + |D₂| + |B| + 1) / b₁ with hQ
  have Q0 : 0 ≤ Q := by positivity
  set M := |s| + |r| + |t| + |x| + |y| + 1 + Q with hM
  set η := min 1 (min (r - s) (t - r)) with hη
  have η1 : η ≤ 1 := min_le_left _ _
  have η2 : η ≤ r - s := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η ≤ t - r := (min_le_right _ _).trans (min_le_right _ _)
  have η0 : 0 < η := lt_min one_pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
  have Ms : |s| ≤ M := by linarith
  have Mr : |r| ≤ M := by linarith
  have Mt : |t| ≤ M := by linarith
  have M0 : -M ≤ M := by linarith
  set ε := min 1 (δ / 4) with hε
  have ε0 : 0 < ε := lt_min one_pos (by linarith)
  have ε1 : ε ≤ 1 := min_le_left _ _
  have ε2 : ε ≤ δ / 4 := min_le_right _ _
  obtain ⟨I, L, hI, hL, lim⟩ := H.boxes M η (by linarith) η0 η1
  have far := H.close M η (by linarith) η0 η1 ε ε0
  -- the open condition
  let π : ℝ → Icc (-M) M := projIcc (-M) M M0
  have πc : Continuous π := continuous_projIcc
  let p₁ := boxPoint Ms Mr η2
  let p₂ := boxPoint Mr Mt η3
  let p₃ := boxPoint Ms Mt (show η ≤ t - s by linarith)
  have c₁ : Continuous p₁ := boxPoint_continuous _ _ _
  have c₂ : Continuous p₂ := boxPoint_continuous _ _ _
  have c₃ : Continuous p₃ := boxPoint_continuous _ _ _
  let J (p : BoxSites M η) : ℝ := p.1 (p₃ (π p.2.1, π p.2.2))
  let F (p : BoxSites M η × Icc (-M) M) : ℝ :=
    p.1.1 (p₁ (π p.1.2.1, p.2)) + p.1.1 (p₂ (p.2, π p.1.2.2)) + δ
  have cJ : Continuous J := continuous_fst.eval (c₃.comp (by fun_prop))
  have cF : Continuous F := (((continuous_fst.comp continuous_fst).eval
    (c₁.comp (by fun_prop))).add ((continuous_fst.comp continuous_fst).eval
      (c₂.comp (by fun_prop)))).add continuous_const
  let O : Set (BoxSites M η) := {p | -B < J p} ∩ {p | ∀ w, F (p, w) < J p}
  have hO : IsOpen O := (isOpen_lt continuous_const cJ).inter (isOpen_all_lt cF cJ)
  -- the scaled sites
  let z (m : ℕ) : ℝ × ℝ := ((σ x m : ℝ) / n m ^ (2 / 3 : ℝ), (σ y m : ℝ) / n m ^ (2 / 3 : ℝ))
  have hz : Tendsto z atTop (𝓝 (x, y)) := (floor_site hl x).prodMk_nhds (floor_site hl y)
  have tz : TendstoInMeasure (μ.prod μ) (fun m (_ : T × T) => z m) atTop fun _ => (x, y) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => hz)
  have key := lim.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := (id : BoxSites M η → BoxSites M η)) continuous_id tz fun _ => aemeasurable_const
  have op := ProbabilityMeasure.le_liminf_measure_open_of_tendsto key.tendsto hO
  have bd (z : ℝ) : ∀ᶠ m in atTop, |(σ z m : ℝ) / n m ^ (2 / 3 : ℝ)| < |z| + 1 :=
    (floor_site hl z).abs.eventually_lt_const (by linarith)
  have πe {a : ℝ} (ha : |a| ≤ M) : ((π a : Icc (-M) M) : ℝ) = a := by
    change ((projIcc (-M) M M0 a : Icc (-M) M) : ℝ) = a
    rw [projIcc_of_mem M0 (abs_le.1 ha)]
  have e : P {ω | -B < K ω s x t y ∧ ∀ w, K ω s x r w + K ω r w t y + δ < K ω s x t y} ≤
      P.map (fun ω => id (L ω, (x, y))) O := by
    rw [Measure.map_apply_of_aemeasurable key.aemeasurable_limit hO.measurableSet]
    refine measure_mono fun ω hω => ?_
    have ex := πe (show |x| ≤ M by linarith)
    have ey := πe (show |y| ≤ M by linarith)
    have j3 : J (L ω, (x, y)) = K ω s x t y := by
      change L ω _ = _
      rw [hL]
      change K ω s (π x) t (π y) = _
      rw [ex, ey]
    refine ⟨?_, fun w => ?_⟩
    · change -B < J (L ω, (x, y))
      rw [j3]
      exact hω.1
    · change L ω _ + L ω _ + δ < J (L ω, (x, y))
      rw [j3, hL, hL]
      change K ω s (π x) r w + K ω r w t (π y) + δ < _
      rw [ex, ey]
      exact hω.2 w
  refine e.trans (op.trans ?_)
  rw [← liminf_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal ((C₁ + C₂ + 1) * Real.exp (-u)))]
  refine liminf_le_liminf ?_
  have farP : ∀ᶠ m in atTop, (μ.prod μ) {w | FarFromField (wholeAxis N A w) (v 0) (n m) M η ε} ≤
      ENNReal.ofReal (1 * Real.exp (-u)) :=
    (far.eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity))).mono fun _ h => h.le
  filter_upwards [bd x, bd y, hl.eventually_gt_atTop 0, G₁P, G₂P, conf₁, conf₂, farP]
    with m bx by' n0 g₁ g₂ k₁ k₂ g₃
  change Measure.map _ (μ.prod μ) O ≤ _
  rw [Measure.map_apply_of_aemeasurable (key.forall_aemeasurable m) hO.measurableSet]
  refine (measure_mono (t := ((G₁ m)ᶜ ∪ (G₂ m)ᶜ) ∪
    ({w | FarFromField (wholeAxis N A w) (v 0) (n m) M η ε} ∪
      {w | ¬ Shells.Cutting (wholeAxis N A w)})) fun a ha => ?_).trans ?_
  · by_contra hn
    obtain ⟨hn₁, hn₂⟩ := not_or.1 hn
    obtain ⟨a₁, a₂⟩ := not_or.1 hn₁
    obtain ⟨nf, hc⟩ := not_or.1 hn₂
    replace a₁ := not_not.1 a₁
    replace a₂ := not_not.1 a₂
    replace hc := not_not.1 hc
    have ex := πe (show |(σ x m : ℝ) / n m ^ (2 / 3 : ℝ)| ≤ M by linarith)
    have ey := πe (show |(σ y m : ℝ) / n m ^ (2 / 3 : ℝ)| ≤ M by linarith)
    obtain ⟨o₁, o₂⟩ : -B < J (I m a, z m) ∧ ∀ w, F ((I m a, z m), w) < J (I m a, z m) := ha
    have j3 : J (I m a, z m) = rescaledField (wholeAxis N A a) (v 0) (n m)
        (latticePoint (n m) s t (σ x m) (σ y m)) := by
      change I m a _ = _
      rw [hI]
      change rescaledField _ _ _ ![s, (π _ : ℝ), t, (π _ : ℝ)] = _
      rw [ex, ey]
      rfl
    obtain ⟨gr, cl⟩ := near_field nf
      (latticePoint_mem (i := σ x m) (j := σ y m) (s := s) (t := t) Ms Mt
      (by linarith) (by linarith) (by linarith))
    rw [← j3] at cl
    obtain ⟨l, q₁, hq₁, q₂, hq₂, eq⟩ := rewards_cut hc
      (mul_le_mul_of_nonneg_left h1.le n0.le) (mul_le_mul_of_nonneg_left h2.le n0.le) gr.1
    have f₁ := k₁ a a₁ (σ x m) l (.inl rfl) q₁ hq₁
    have f₂ := k₂ a a₂ l (σ y m) (.inr rfl) q₂ hq₂
    have sum : rescaledReward (wholeAxis N A a) (v 0) (n m) s t (σ x m) (σ y m) =
        (q₁ - v 0 * n m * (r - s)) / n m ^ (1 / 3 : ℝ) +
          (q₂ - v 0 * n m * (t - r)) / n m ^ (1 / 3 : ℝ) := by
      rw [rescaledReward, eq]; ring
    have cl' := abs_le.1 cl
    have d₂ : 0 ≤ b₂ * |(l : ℝ) / n m ^ (2 / 3 : ℝ) - σ y m / n m ^ (2 / 3 : ℝ)| := by positivity
    have d₁ : |(σ x m : ℝ) / n m ^ (2 / 3 : ℝ) - l / n m ^ (2 / 3 : ℝ)| ≤ Q := by
      rw [hQ, le_div_iff₀ hb₁]
      linarith [le_abs_self D₁, le_abs_self D₂, le_abs_self B]
    have hlM : |(l : ℝ) / n m ^ (2 / 3 : ℝ)| ≤ M := by
      have := abs_sub_abs_le_abs_sub ((l : ℝ) / n m ^ (2 / 3 : ℝ)) (σ x m / n m ^ (2 / 3 : ℝ))
      rw [abs_sub_comm] at this
      linarith
    obtain ⟨gr₁, cl₁⟩ := near_field nf
      (latticePoint_mem (i := σ x m) (j := l) (s := s) (t := r) Ms Mr
      (by linarith) hlM η2)
    obtain ⟨gr₂, cl₂⟩ := near_field nf
      (latticePoint_mem (i := l) (j := σ y m) (s := r) (t := t) Mr Mt
      hlM (by linarith) η3)
    have o := o₂ (π ((l : ℝ) / n m ^ (2 / 3 : ℝ)))
    have j12 : F ((I m a, z m), π ((l : ℝ) / n m ^ (2 / 3 : ℝ))) =
        rescaledField (wholeAxis N A a) (v 0) (n m) (latticePoint (n m) s r (σ x m) l) +
          rescaledField (wholeAxis N A a) (v 0) (n m) (latticePoint (n m) r t l (σ y m)) + δ := by
      change I m a _ + I m a _ + δ = _
      rw [hI, hI]
      change rescaledField _ _ _ ![s, (π _ : ℝ), r, (π _ : ℝ)] +
        rescaledField _ _ _ ![r, (π _ : ℝ), t, (π _ : ℝ)] + δ = _
      rw [ex, ey, πe hlM]
      rfl
    rw [j12] at o
    have ρ0 : 0 ≤ n m ^ (1 / 3 : ℝ) := Real.rpow_nonneg n0.le _
    have r₁ : (q₁ - v 0 * n m * (r - s)) / n m ^ (1 / 3 : ℝ) ≤
        rescaledReward (wholeAxis N A a) (v 0) (n m) s r (σ x m) l :=
      div_le_div_of_nonneg_right (sub_le_sub_right (gr₁.2 hq₁) _) ρ0
    have r₂ : (q₂ - v 0 * n m * (t - r)) / n m ^ (1 / 3 : ℝ) ≤
        rescaledReward (wholeAxis N A a) (v 0) (n m) r t l (σ y m) :=
      div_le_div_of_nonneg_right (sub_le_sub_right (gr₂.2 hq₂) _) ρ0
    have := abs_le.1 cl₁
    have := abs_le.1 cl₂
    linarith
  · refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _)
      (measure_union_le _ _)).trans ?_)
    rw [cutting_ae hα hm, add_zero]
    refine (add_le_add (add_le_add g₁ g₂) g₃).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end TetrominoDeposition.Goe
