/-
Le Chen. T:sh-order. The confined gains near zero and near ±r are independent,
and those at r and -r have the same mean. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Twin.Moments
public import TetrominoDeposition.Endgame.TripleSeparatedClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Twin

open Graphical Cell Endgame
open Triple.Separation Triple.Physical

universe u

/-- The gain at y with the whole path confined to radius k about y. -/
def boxGain (ρ v : ℝ) (s : Time) (y : ℤ) (k : ℕ) (n : Counts) (X : Profile ℝ) : ℝ :=
  boxed ρ .path y k n full s X - s * v - X y

section Translate

variable {ρ v : ℝ} {n : Counts} {s : Time} {X : Profile ℝ}

lemma move_boxed (r : ℝ) (d : ℤ) :
    boxed ρ .path 0 r (shift d n) full s (shift d X) = boxed ρ .path d r n full s X := by
  unfold boxed
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨cs, x, _, ⟨⟨q, hq⟩, rfl⟩, hb, rfl⟩
    refine ⟨cs, x + d, _, ⟨⟨q, ?_⟩, rfl⟩, ?_, rfl⟩
    · exact back_route (n := n) (b := marks full) (d := d) hq
    · simpa [Near, Within, distance] using hb
  · rintro ⟨cs, x, _, ⟨⟨q, hq⟩, rfl⟩, hb, rfl⟩
    refine ⟨cs, x - d, _, ⟨⟨q, ?_⟩, rfl⟩, ?_, by simp [shift]⟩
    · have h := move_route hq d
      rw [sub_self] at h
      exact h
    · simpa [Near, Within, distance] using hb

lemma move_gain (k : ℕ) (d : ℤ) :
    boxGain ρ v s 0 k (shift d n) (shift d X) = boxGain ρ v s d k n X := by
  unfold boxGain
  rw [move_boxed, show shift d X 0 = X d by simp [shift]]

end Translate

/-- One reader gives the confined gain from the clocks and the bonds inside the box. -/
lemma box_reader {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) (s : Time) (y : ℤ) (k : ℕ) :
    ∃ R : WindowRecord → ℝ, Measurable R ∧
      ∀ (n : Counts) (X : Profile ℝ) (z : WindowRecord), good n →
        (∀ i, distance i y ≤ k → n i = z.1.1 i ∧ (∀ j, full (i, j) = z.1.2 (i, j)) ∧
          z.2 i = bonds X i) → R z = boxGain ρ v s y k n X := by
  obtain ⟨R, hR, e⟩ := slabPaths.2.2.2.1 ρ hρ s y k k.cast_nonneg
  refine ⟨fun z => R z - s * v, hR.sub_const _, fun n X z hn h => ?_⟩
  have := e n full X z hn (fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩) fun i hi _ => (h i hi).2.2
  simp only [this, boxGain]
  ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {ρ v : ℝ} {b : ℝ → ℝ}
  {A C c t₀ ε : ℝ} {d : ℝ≥0}

/-- The record of all marks, in the form of the one-cell argument. Its scale is not used. -/
def plain (N : Ω → Counts) : LocalData Ω where
  N := N
  A := fun _ => full
  v := 0
  B := fun _ => 0

lemma plain_clocks (hN : Clocks P N) : MarkedClocks 1 P (plain N).N (plain N).A :=
  all_true (pathLayer.1 _ P N hN (1, true) (.inr rfl))

omit [MeasurableSpace Ω] in
lemma far_parts (n r : ℕ) (w : Profile ℝ × Ω) :
    Triple.cutG (slabFar ρ v N n r w) =
      boxGain ρ v (2 * (n : Time)) 0 (r / 8) (N w.2) w.1 -
        boxGain ρ v n 0 (r / 8) (N w.2) w.1 ∧
    Triple.cutJ (slabFar ρ v N n r w) =
      boxGain ρ v n r (r / 8) (N w.2) w.1 - boxGain ρ v n (-(r : ℤ)) (r / 8) (N w.2) w.1 := by
  constructor
  all_goals
    simp only [Triple.cutG, Triple.cutJ, slabFar, Triple.readEnds, Triple.readMiddle, slabMiddle,
      slabCuts, gainAt, lossAt, Gains.gain_eq, boxGain]
    ring

/-- The clocks and the bonds in the central interval are independent of those outside. -/
lemma split_pairs (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d)
    (n : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    let f := fun w : Ω × Profile ℝ => slabFar ρ v N n r w.swap
    IndepFun (fun w => ((f w).2.1, Triple.cutG (f w)))
      (fun w => (Triple.outer (f w), Triple.cutJ (f w))) (P.prod ν) := by
  intro f
  let m : ℤ := (r / 2 : ℕ)
  let S := central r
  obtain ⟨R₂, m₂, e₂⟩ := box_reader hρ v (2 * (n : Time)) 0 (r / 8)
  obtain ⟨R₁, m₁, e₁⟩ := box_reader hρ v n 0 (r / 8)
  obtain ⟨Rp, mp, ep⟩ := box_reader hρ v n r (r / 8)
  obtain ⟨Rm, mm, em⟩ := box_reader hρ v n (-(r : ℤ)) (r / 8)
  have hm : m ≤ (r : ℤ) := by dsimp [m]; omega
  have hl : Ico (-(r : ℤ)) (-m) ⊆ Sᶜ := fun i hi h =>
    (not_lt_of_ge (mem_Ico.mp h).1) (mem_Ico.mp hi).2
  have hu : Ico m (r : ℤ) ⊆ Sᶜ := fun i hi h =>
    (not_lt_of_ge (mem_Ico.mp hi).1) (mem_Ico.mp h).2
  have hi := (record_split (plain_clocks hN) hw S).comp
    ((span_meas (-m) m).prodMk (m₂.sub m₁))
    (((span_meas (-(r : ℤ)) (-m)).add (span_meas m r)).prodMk (mp.sub mm))
  have hg : ∀ᵐ w ∂P.prod ν, good (N w.1) :=
    Measure.quasiMeasurePreserving_fst.ae (depth_and_good hN).2
  refine hi.congr (hg.mono fun w hn => ?_) (hg.mono fun w hn => ?_)
  · refine Prod.ext ?_ ?_
    · exact record_sum (plain N) w (-m) m (by dsimp [m]; omega) (Subset.refl S)
    · refine Eq.trans ?_ (far_parts n r w.swap).1.symm
      exact congrArg₂ (· - ·)
        (e₂ _ _ _ hn fun i hi => record_at (plain N) w (middle_box hr i hi))
        (e₁ _ _ _ hn fun i hi => record_at (plain N) w (middle_box hr i hi))
  · refine Prod.ext ?_ ?_
    · change spanSum (record Sᶜ (plain N) w).2 (-(r : ℤ)) (-m) +
        spanSum (record Sᶜ (plain N) w).2 m r =
          w.2 r - w.2 (-(r : ℤ)) - (w.2 m - w.2 (-m))
      rw [record_sum (plain N) w _ _ (neg_le_neg hm) hl, record_sum (plain N) w _ _ hm hu]
      ring
    · refine Eq.trans ?_ (far_parts n r w.swap).2.symm
      exact congrArg₂ (· - ·)
        (ep _ _ _ hn fun i hi => record_at (plain N) w (right_box hr i hi))
        (em _ _ _ hn fun i hi => record_at (plain N) w (left_box hr i hi))

/-- The law of the confined gain does not depend on the output. -/
lemma box_law (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (s : Time)
    (k : ℕ) (y z : ℤ) :
    IdentDistrib (fun w : Ω × Profile ℝ => boxGain ρ v s y k (N w.1) w.2)
      (fun w => boxGain ρ v s z k (N w.1) w.2) (P.prod ν) (P.prod ν) := by
  obtain ⟨R, hR, e⟩ := box_reader hρ v s 0 k
  have hc := plain_clocks hN
  have h (a : ℤ) : (R ∘ rebase (plain N) a) =ᵐ[P.prod ν]
      fun w => boxGain ρ v s a k (N w.1) w.2 := by
    have hg : ∀ᵐ w ∂P.prod ν, good (shift a (N w.1)) :=
      Measure.quasiMeasurePreserving_fst.ae
        (depth_and_good (cell_inputs (shifted_inputs hc a)).1).2
    filter_upwards [hg] with w hn
    rw [← move_gain]
    refine e _ _ _ hn fun i _ => ⟨rfl, fun _ => rfl, ?_⟩
    change w.2 (i + a + 1) - w.2 (i + a) = w.2 (i + 1 + a) - w.2 (i + a)
    rw [show i + a + 1 = i + 1 + a by omega]
  have hh := (rebase_law hc hw y z).comp hR
  exact (IdentDistrib.of_ae_eq hh.aemeasurable_fst (h y)).symm.trans
    (hh.trans (IdentDistrib.of_ae_eq hh.aemeasurable_snd (h z)))

lemma swap_has (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (r : ℕ → ℕ) (n : ℕ) :
    HasLaw (fun w : Ω × Profile ℝ => slabFar ρ v N n (r n) w.swap)
      ((twoSlabLaws ρ v ν r P N).far n) (P.prod ν) :=
  (far_has (v := v) (ν := ν) hN hρ r n).fun_comp
    ⟨measurable_swap.aemeasurable, Measure.prod_swap⟩

theorem separated (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hT : SlabTails ρ v b C c t₀ P N)
    (hb : SlabScale b A t₀) (hw : Gaussian.Walk ν d) (hg : GainMoments.{u} ρ v b C c t₀ ν)
    (hc : ConfinedPaths.{u} ρ v b C c t₀ ν) (hε : 0 < ε) :
    let r := Doubling.radius (fun n : ℕ => b n) ε
    Triple.Separated (twoSlabLaws ρ v ν r P N).far := by
  intro r
  obtain ⟨K, t₁, -, hk⟩ := hg 1 le_rfl
  obtain ⟨K', t₂, -, hk'⟩ := hc (1 / 16) ε 1 1 (by norm_num) hε le_rfl zero_lt_one
  filter_upwards [radius_ge_two hε (scale_one hb), cut_radius hε (scale_one hb),
    cast_ge t₁, cast_ge t₂] with n hr hcut h₁ h₂
  obtain ⟨m, hm, hr'⟩ := hcut
  have hl := swap_has (v := v) (ν := ν) hN hρ r n
  have ho : Measurable Triple.outer :=
    (((measurable_pi_apply Triple.Middle.walkPlus).comp measurable_fst).sub
      ((measurable_pi_apply Triple.Middle.walkMinus).comp measurable_fst)).sub measurable_snd.fst
  have h : IndepFun (fun s : Triple.FarSample => (s.2.1, Triple.cutG s))
      (fun s => (Triple.outer s, Triple.cutJ s)) ((twoSlabLaws ρ v ν r P N).far n) :=
    on_image hl (measurable_snd.fst.prodMk Triple.Far.measurable_cutG)
      (ho.prodMk Triple.Far.measurable_cutJ) (split_pairs hN hρ hw n hr)
  refine ⟨h.symm.comp measurable_id measurable_snd, h.comp measurable_id measurable_snd, ?_⟩
  have hi (y : ℤ) : Integrable (fun w : Ω × Profile ℝ =>
      boxGain ρ v n y (r n / 8) (N w.1) w.2) (P.prod ν) := by
    have a := moment_one (hk Ω P N hN hT n h₁ n (early n) y)
    have b' := (hk' Ω P N hN hT n h₂ n (early n) y m hm .path).2
    rw [hr'] at b'
    have h := (Measure.measurePreserving_swap (μ := P) (ν := ν)).integrable_comp_of_integrable
      (a.sub (moment_one b'))
    refine h.congr (.of_forall fun w => ?_)
    simp only [Function.comp, Pi.sub_apply, gainAt, lossAt, Gains.gain_eq, boxGain, Prod.swap]
    ring
  rw [← hl.integral_comp Triple.Far.measurable_cutJ.aestronglyMeasurable]
  have e : (Triple.cutJ ∘ fun w : Ω × Profile ℝ => slabFar ρ v N n (r n) w.swap) =
      fun w => boxGain ρ v n (r n) (r n / 8) (N w.1) w.2 -
        boxGain ρ v n (-(r n : ℤ)) (r n / 8) (N w.1) w.2 :=
    funext fun w => (far_parts n (r n) w.swap).2
  rw [e, integral_sub (hi _) (hi _),
    (box_law hN hρ hw n (r n / 8) (r n) (-(r n : ℤ))).integral_eq, sub_self]

end TetrominoDeposition.Sh.Twin
