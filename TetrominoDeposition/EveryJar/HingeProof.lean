/-
Le Chen. T:line-variance (c): proof of `JarHingeSupply`. The means of the gains in
growing boxes converge to the increment of the hinge expectation. Book, Chapter 13 (L:jar-gap,
Step 3, E:jar-hinge). The single cell version is Cell/LimitGain.lean.
-/
module

public import TetrominoDeposition.EveryJar.HingeSupplyTarget
public import TetrominoDeposition.EveryJar.HingeWindow
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.EveryJar

open Graphical LineVariance

/-- The maximum on the line. -/
def jarLineTop (n : Counts) (b : Marks) (t : Time) (d p : ℤ) : ℤ :=
  max (lineHeight n b t 0 : ℤ) (lineHeight n b t d + p)

lemma line_top_eq (n : Counts) (b : Marks) (t : Time) (d p : ℤ) : jarLineTop n b t d p =
    lineHeight n b t d + p + max (jarSlope n b t d - p) 0 := by
  unfold jarLineTop jarSlope
  omega

/-- The labels without the last site of the box, read as sites. -/
lemma ordinary_decode (a : ℤ) {L : ℕ} (w : List (JarLabel L)) : jarOrdinary (w.map (jarDecode a)) =
    (w.map (jarLocate a)).filter fun z => decide (z.1 + 1 < a + L) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    let f := fun z : JarLetter => decide (z.1 + 1 < a + L)
    by_cases hz : z.1.val + 1 < L
    · have hf : f (jarLocate a z) = true := decide_eq_true (by change a + _ + 1 < _; omega)
      have e : jarDecode a z = (some (a + z.1.val), z.2) := by
        rw [jarDecode, ite_eq_left hz]
      have s := List.filter_cons_of_pos (l := w.map (jarLocate a)) hf
      rw [List.map_cons, List.map_cons, e]
      exact (congrArg (List.cons (jarLocate a z)) ih).trans s.symm
    · have hf : ¬f (jarLocate a z) = true := fun h => by
        have h' : a + (z.1.val : ℤ) + 1 < a + L := of_decide_eq_true h
        omega
      have e : jarDecode a z = (none, z.2) := by rw [jarDecode, ite_eq_right hz]
      have s := List.filter_cons_of_neg (l := w.map (jarLocate a)) hf
      rw [List.map_cons, List.map_cons, e]
      exact ih.trans s.symm

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {t : Time}

lemma height_integrable (mom : ∀ x, HeightMoments P N B t x) (x : ℤ) :
    Integrable (fun ω => (lineHeight (N ω) (B ω) t x : ℝ)) P :=
  ((mom x).power 1 (by simp)).integrable le_rfl

lemma slope_mean (mom : ∀ x, HeightMoments P N B t x) (pairs : ∀ x y, HeightPairs P N B t x y)
    (d : ℤ) : Integrable (fun ω => (jarSlope (N ω) (B ω) t d : ℝ)) P ∧
      ∫ ω, (jarSlope (N ω) (B ω) t d : ℝ) ∂P = 0 := by
  have e : (fun ω => (jarSlope (N ω) (B ω) t d : ℝ)) =
      fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ) - lineHeight (N ω) (B ω) t d := by
    funext ω
    simp only [jarSlope]
    push_cast
    rfl
  rw [e]
  refine ⟨(height_integrable mom 0).sub (height_integrable mom d), ?_⟩
  rw [integral_sub (height_integrable mom 0) (height_integrable mom d), (pairs 0 d).mean, sub_self]

lemma hinge_integrable (mom : ∀ x, HeightMoments P N B t x)
    (pairs : ∀ x y, HeightPairs P N B t x y) (d p : ℤ) :
    Integrable (fun ω => ((max (jarSlope (N ω) (B ω) t d - p) 0 : ℤ) : ℝ)) P := by
  have := ((slope_mean mom pairs d).1.sub (integrable_const (p : ℝ))).pos_part
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.sub_apply]
  push_cast
  rfl

/-- The mean of the maximum on the line. -/
lemma line_top_mean (mom : ∀ x, HeightMoments P N B t x)
    (pairs : ∀ x y, HeightPairs P N B t x y) (d p : ℤ) :
    ∫ ω, (jarLineTop (N ω) (B ω) t d p : ℝ) ∂P =
      (∫ ω, (lineHeight (N ω) (B ω) t 0 : ℝ) ∂P) + p + jarHinge P N B t d p := by
  have i := height_integrable mom d
  have ic : Integrable (fun _ : Ω => (p : ℝ)) P := integrable_const _
  have e : (fun ω => (jarLineTop (N ω) (B ω) t d p : ℝ)) = fun ω =>
      (lineHeight (N ω) (B ω) t d : ℝ) + p +
        ((max (jarSlope (N ω) (B ω) t d - p) 0 : ℤ) : ℝ) := by
    funext ω
    rw [line_top_eq]
    push_cast
    rfl
  rw [e]
  refine (integral_add (f := fun ω => (lineHeight (N ω) (B ω) t d : ℝ) + p) (i.add ic)
    (hinge_integrable mom pairs d p)).trans ?_
  rw [integral_add i ic, integral_const, probReal_univ, one_smul, (pairs 0 d).mean]
  rfl

/-- Dominated convergence along windows that grow to the line. -/
lemma windows_mean (word : JarBoxReads) (race : WordSearch)
    (path : ∀ n, good n → ∀ b, HeightPaths n b) (hg : ∀ᵐ ω ∂P, good (N ω))
    (mom : ∀ x, HeightMoments P N B t x) (d p : ℤ) {lo hi : ℕ → ℤ} (hl : ∀ q : ℕ, lo q ≤ -q)
    (hh : ∀ q : ℕ, (q : ℤ) < hi q) {W : ℕ → Ω → List JarLetter}
    (hW : ∀ q ω, regular (N ω) → JarReads (lo q) (hi q) (N ω) (B ω) t (W q ω))
    (mW : ∀ q, AEMeasurable (fun ω => (jarTop d p (W q ω) : ℝ)) P) :
    (∀ q, Integrable (fun ω => (jarTop d p (W q ω) : ℝ)) P) ∧
      Tendsto (fun q => ∫ ω, (jarTop d p (W q ω) : ℝ) ∂P) atTop
        (𝓝 (∫ ω, (jarLineTop (N ω) (B ω) t d p : ℝ) ∂P)) := by
  let C := fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ) + lineHeight (N ω) (B ω) t d + |(p : ℝ)|
  have iC : Integrable C P :=
    ((height_integrable mom 0).add (height_integrable mom d)).add (integrable_const _)
  have bound (q : ℕ) : ∀ᵐ ω ∂P, ‖(jarTop d p (W q ω) : ℝ)‖ ≤ C ω := by
    filter_upwards [hg] with ω hω
    have r := hW q ω hω.1
    have h0 := window_le word race hω (path _ hω (B ω)) r 0
    have hd := window_le word race hω (path _ hω (B ω)) r d
    have key : |jarTop d p (W q ω)| ≤
        (lineHeight (N ω) (B ω) t 0 : ℤ) + lineHeight (N ω) (B ω) t d + |p| := by
      unfold jarTop
      have := neg_abs_le p
      have := le_abs_self p
      rw [abs_le]
      constructor <;> omega
    have real := (Int.cast_le (R := ℝ)).2 key
    push_cast at real
    rw [Real.norm_eq_abs]
    exact real
  refine ⟨fun q => iC.mono' (mW q).aestronglyMeasurable (bound q),
    tendsto_integral_of_dominated_convergence C (fun q => (mW q).aestronglyMeasurable) iC bound ?_⟩
  filter_upwards [hg] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [window_height word race hω (path _ hω (B ω)) hl hh 0,
    window_height word race hω (path _ hω (B ω)) hl hh d] with q h0 hd
  have r := hW q ω hω.1
  rw [jarTop, h0 _ r, hd _ r]
  rfl

end Mean

/-- **C9 of T:line-variance (c).** -/
theorem jarHingeSupply.{u} : JarHingeSupply.{u} := by
  intro model race word _ paired
  refine ⟨jar_word_gain race.1, ?_⟩
  intro μ _ Ω _ P _ N B h t d hd
  obtain ⟨hg, mom', pairs'⟩ := (model.2 μ).2.2 Ω P N B h
  have mom := mom' t
  have pairs := pairs' t
  have reads : JarBoxReads := fun d L _ n hn b t => ((word d L).1 n hn b t).1
  have gain := (jar_word_gain race.1).2 d hd
  refine ⟨(slope_mean mom pairs d).1, (slope_mean mom pairs d).2, fun p => ?_⟩
  -- The ordinary word lists the launches at the sites -q, ..., q.
  have ordinary := windows_mean (P := P) reads race.2.1 model.1 hg mom d p
    (lo := fun q => (-q : ℤ)) (hi := fun q => (-q : ℤ) + (2 * q + 2 : ℕ) - 1)
    (W := fun q ω => jarOrdinary (jarBoxLaunches (N ω) (B ω) t q))
    (fun _ => le_rfl) (fun q => by push_cast; omega)
    (fun q ω hω => ((word (-q : ℤ) (2 * q + 2)).1 (N ω) hω (B ω) t).2)
    (fun q => by
      have m := (paired (-q : ℤ) (2 * q + 2) t (jarStart d p, 0) μ Ω P N B h fun v =>
        (jarTop d p (v.filter fun z => decide (z.1 + 1 < (-q : ℤ) + (2 * q + 2 : ℕ))) :
          ℝ)).aemeasurable_snd
      simpa only [jarBoxLaunches, ordinary_decode] using m)
  -- The paired word has the law of the word at the sites -q, ..., q + 1.
  have law (q : ℕ) := paired (-q : ℤ) (2 * q + 2) t (jarStart d p, 0) μ Ω P N B h fun v =>
    (jarTop (d + 1) p v : ℝ)
  have full := windows_mean (P := P) reads race.2.1 model.1 hg mom (d + 1) p
    (lo := fun q => (-q : ℤ)) (hi := fun q => (-q : ℤ) + (2 * q + 2 : ℕ))
    (W := fun q ω => (jarSegment (-q : ℤ) (2 * q + 2) (N ω) (B ω) t).map (jarLocate (-q : ℤ)))
    (fun _ => le_rfl) (fun q => by push_cast; omega)
    (fun q ω hω => reads (-q : ℤ) (2 * q + 2) (N ω) hω (B ω) t)
    (fun q => (law q).aemeasurable_snd)
  let E := fun (q : ℕ) (ω : Ω) => (jarTop (d + 1) p
    (jarBoxWord (-q : ℤ) (2 * q + 2) (jarStart d p, 0) (jarBoxLaunches (N ω) (B ω) t q)) : ℝ)
  have iE (q : ℕ) : Integrable (E q) P := (law q).integrable_iff.2 (full.1 q)
  have mE (q : ℕ) : ∫ ω, E q ω ∂P = _ := (law q).integral_eq
  have split (q : ℕ) : (fun ω => (jarBoxGain (N ω) (B ω) t d p q : ℝ)) = fun ω =>
      E q ω - (jarTop d p (jarOrdinary (jarBoxLaunches (N ω) (B ω) t q)) : ℝ) := by
    funext ω
    exact Int.cast_sub _ _
  have positive (q : ℕ) (ω : Ω) : (0 : ℝ) ≤ (jarBoxGain (N ω) (B ω) t d p q : ℝ) :=
    Int.cast_nonneg ((gain p (jarBoxLaunches (N ω) (B ω) t q)).2 (-q : ℤ) (2 * q + 2))
  have limit : Tendsto (fun q => ∫ ω, (jarBoxGain (N ω) (B ω) t d p q : ℝ) ∂P) atTop
      (𝓝 (jarHinge P N B t (d + 1) p - jarHinge P N B t d p)) := by
    have key := full.2.sub ordinary.2
    rw [line_top_mean mom pairs, line_top_mean mom pairs, add_sub_add_left_eq_sub] at key
    refine key.congr fun q => ?_
    rw [split q, integral_sub (iE q) (ordinary.1 q), mE q]
  refine ⟨hinge_integrable mom pairs d p, ?_, fun q => ⟨?_, positive q⟩, limit, ?_⟩
  · filter_upwards [hg] with ω hω
    obtain ⟨M, hM⟩ := reach_bounded reads race.2.1 hω (B ω) t d p
    have wide (q : ℕ) : (q : ℤ) < (-q : ℤ) + (2 * q + 2 : ℕ) - 1 := by push_cast; omega
    filter_upwards [eventually_ge_atTop (M + 4),
      window_height (t := t) reads race.2.1 hω (model.1 _ hω (B ω)) (lo := fun q => (-q : ℤ))
        (fun _ => le_rfl) wide 0,
      window_height (t := t) reads race.2.1 hω (model.1 _ hω (B ω)) (lo := fun q => (-q : ℤ))
        (fun _ => le_rfl) wide d] with q hq h0 hd'
    have r := ((word (-q : ℤ) (2 * q + 2)).1 (N ω) hω.1 (B ω) t).2
    refine ⟨?_, ?_⟩
    · have e0 := h0 _ r
      have e1 := hd' _ r
      change max (jarWordHeight (jarOrdinary (jarBoxLaunches (N ω) (B ω) t q)) 0 : ℤ) _ = _
      rw [jarBoxLaunches, e0, e1]
    · exact inside_of_bound (M := M) _ _ (by simp only [abs_zero]; positivity) (hM _ _ _ r)
        (by omega) (by push_cast; omega)
  · change Integrable (fun ω => (jarBoxGain (N ω) (B ω) t d p q : ℝ)) P
    rw [split q]
    exact (iE q).sub (ordinary.1 q)
  · exact sub_nonneg.1 (ge_of_tendsto limit (Eventually.of_forall fun q =>
      integral_nonneg (positive q)))

end TetrominoDeposition.EveryJar
