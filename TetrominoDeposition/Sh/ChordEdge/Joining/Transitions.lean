/-
Le Chen. P:sh-chord B2. Transitions between levels about a moving centre. Adapted from
Cell/Edge/JoinMoments. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Block

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Edge (meas_dep meas_dep_set mp_integral mp_lintegral slice_bound)

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-! ### Chains -/

section Chain

variable (P : Plan)

lemma pc_nonneg (j : ℕ) : ∀ (a : Time) (f : Film), 0 ≤ (P.pc j a f).2 := by
  induction j with
  | zero => intros; simp [Plan.pc]
  | succ j ih =>
    intro a f
    exact add_nonneg (ih _ _) (blk_nonneg _ _ _ _ _ _ _)

/-- The chain at offset 0, peeled at its earliest level. -/
lemma pc_succ_zero (j : ℕ) (g : Film) :
    P.pc (j + 1) 0 g =
      let K := (P.pc j 0 (late (P.dur j) g)).1
      let e := roll (-K) (early (P.dur j) g)
      (K + ((P.kit j).blk P.v0 (P.typ j (P.x - K)) (P.nn j) 0 0 e).1,
        (P.pc j 0 (late (P.dur j) g)).2 +
          ((P.kit j).blk P.v0 (P.typ j (P.x - K)) (P.nn j) 0 0 e).2) := by
  have h := pc_late P j (P.dur j) 0 g
  rw [add_zero] at h
  simp only [Plan.pc, zero_add, h]
  set K := (P.pc j (P.dur j) g).1
  rw [blk_roll _ _ _ _ 0 K g, ← blk_early _ _ _ _ 0 (P.dur j) 0 (roll (-K) g)
    (by rw [zero_add]; rfl), ← roll_early]

lemma pcGood_succ_zero (j : ℕ) (g : Film) :
    P.pcGood (j + 1) 0 g ↔
      P.pcGood j 0 (late (P.dur j) g) ∧
        (P.kit j).blkGood P.v0 (P.typ j (P.x - (P.pc j 0 (late (P.dur j) g)).1)) (P.nn j) 0 0
          (roll (-(P.pc j 0 (late (P.dur j) g)).1) (early (P.dur j) g)) := by
  have h := pc_late P j (P.dur j) 0 g
  have h' := pcGood_late P j (P.dur j) 0 g
  rw [add_zero] at h h'
  simp only [Plan.pcGood, zero_add, h, h']
  set K := (P.pc j (P.dur j) g).1
  rw [blkGood_roll _ _ _ _ 0 K g, ← blkGood_early _ _ _ _ 0 (P.dur j) 0 (roll (-K) g)
    (by rw [zero_add]; rfl), ← roll_early]

variable (hc : Inputs μ ρ frames labels) (hch : ∀ i b, Measurable ((P.kit i).ch b))
  (hwt : ∀ i b, Measurable ((P.kit i).wt b))
include hc hch hwt

lemma pc_skew (j : ℕ) :
    MeasurePreserving (fun g => (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1)
      (early (P.dur j) g))) ρ (ρ.prod (pastLaw ρ (P.dur j))) :=
  skew_mp hc (P.dur j) (K := fun G => -(P.pc j 0 G).1)
    ((measurable_of_countable (fun z : ℤ => -z)).comp (pc_meas P hch hwt j 0).1)

/-- Expected shortfall of a chain. -/
theorem pc_sf {c : ℕ → ℝ≥0∞} :
    ∀ j, (∀ i < j, ∀ b, ∫⁻ G, ENNReal.ofReal ((P.kit i).sf P.v0 b (early (P.kit i).l G)) ∂ρ ≤ c i) →
      ∫⁻ g, ENNReal.ofReal (P.pc j 0 g).2 ∂ρ ≤ ∑ i ∈ range j, (P.nn i : ℝ≥0∞) * c i := by
  intro j
  induction j with
  | zero => intro; simp [Plan.pc]
  | succ j ih' =>
    intro hS
    have ih := ih' fun i hi => hS i (Nat.lt_succ_of_lt hi)
    have hm := pc_meas P hch hwt j 0
    have hΨ := pc_skew P hc hch hwt j
    have hb := fun (z : ℤ) =>
      blk_meas (P.kit j) P.v0 (P.typ j (P.x - z)) (hch j) (hwt j) (P.nn j) 0 0
    set F : Film × Film → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (P.pc j 0 p.1).2 + ENNReal.ofReal
        ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).2 with hF
    have hB2 : Measurable fun p : Film × Film => ENNReal.ofReal
        ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).2 :=
      ENNReal.measurable_ofReal.comp (meas_dep (K := fun p : Film × Film => (P.pc j 0 p.1).1)
        (hm.1.comp measurable_fst)
        (F := fun z p => ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 p.2).2)
        fun z => (hb z).2.1.comp measurable_snd)
    have hFm : Measurable F :=
      (ENNReal.measurable_ofReal.comp (hm.2.1.comp measurable_fst)).add hB2
    have e1 : (fun g => ENNReal.ofReal (P.pc (j + 1) 0 g).2) =
        fun g => F (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1) (early (P.dur j) g)) := by
      funext g
      rw [pc_succ_zero, hF]
      exact ENNReal.ofReal_add (pc_nonneg P j _ _) (blk_nonneg _ _ _ _ _ _ _)
    rw [e1, hΨ.lintegral_comp hFm, hF]
    beta_reduce
    rw [lintegral_add_left (f := fun p : Film × Film => ENNReal.ofReal (P.pc j 0 p.1).2)
      (ENNReal.measurable_ofReal.comp (hm.2.1.comp measurable_fst))]
    have e2 : ∫⁻ p : Film × Film, ENNReal.ofReal (P.pc j 0 p.1).2 ∂(ρ.prod (pastLaw ρ (P.dur j))) =
        ∫⁻ G, ENNReal.ofReal (P.pc j 0 G).2 ∂ρ :=
      mp_lintegral measurePreserving_fst (g := fun G => ENNReal.ofReal (P.pc j 0 G).2)
        (ENNReal.measurable_ofReal.comp hm.2.1)
    have e3 : ∫⁻ p : Film × Film, ENNReal.ofReal
        ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).2
          ∂(ρ.prod (pastLaw ρ (P.dur j))) ≤ (P.nn j : ℝ≥0∞) * c j := by
      rw [lintegral_prod _ hB2.aemeasurable]
      refine (lintegral_mono fun G => ?_).trans
        (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))
      show _ ≤ (P.nn j : ℝ≥0∞) * c j
      set z := (P.pc j 0 G).1
      have hz := (hb z).2.1
      dsimp only
      rw [← mp_lintegral (save_early ρ (P.dur j))
        (g := fun e => ENNReal.ofReal ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).2)
        (ENNReal.measurable_ofReal.comp hz)]
      have e4 : ∀ g, (P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 (early (P.dur j) g) =
          (P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 g := fun g =>
        blk_early _ _ _ _ 0 (P.dur j) 0 g (by rw [zero_add]; rfl)
      simp only [e4]
      exact blk_sf (P.kit j) P.v0 (P.typ j (P.x - z)) hc (hch j) (hwt j) (hS j (Nat.lt_succ_self j))
        (P.nn j)
    rw [e2, Finset.sum_range_succ]
    exact add_le_add ih e3

/-- Every window of a chain is good, almost surely. -/
theorem pc_good :
    ∀ j, (∀ i < j, ∀ b, pastLaw ρ (P.kit i).l ((P.kit i).goodSet b)ᶜ = 0) →
      ρ {g | ¬ P.pcGood j 0 g} = 0 := by
  intro j
  induction j with
  | zero => intro; simp [Plan.pcGood]
  | succ j ih' =>
    intro hG
    have ih := ih' fun i hi => hG i (Nat.lt_succ_of_lt hi)
    have hm := pc_meas P hch hwt j 0
    have hΨ := pc_skew P hc hch hwt j
    have hb := fun (z : ℤ) =>
      blk_meas (P.kit j) P.v0 (P.typ j (P.x - z)) (hch j) (hwt j) (P.nn j) 0 0
    set S : Set (Film × Film) := {p | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1))
      (P.nn j) 0 0 p.2}
    have hS : MeasurableSet S :=
      (meas_dep_set (K := fun p : Film × Film => (P.pc j 0 p.1).1) (hm.1.comp measurable_fst)
        (S := fun z => {p : Film × Film | (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 p.2})
        fun z => measurable_snd (hb z).2.2).compl
    have hsub : {g | ¬ P.pcGood (j + 1) 0 g} ⊆
        late (P.dur j) ⁻¹' {G | ¬ P.pcGood j 0 G} ∪
          (fun g => (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1)
            (early (P.dur j) g))) ⁻¹' S := by
      intro g hg
      simp only [Set.mem_ofPred_eq, pcGood_succ_zero, not_and_or] at hg
      rcases hg with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
    rw [(late_mp hc (P.dur j)).measure_preimage (show MeasurableSet {G | ¬ P.pcGood j 0 G} from
      hm.2.2.compl).nullMeasurableSet, ih, zero_add]
    refine le_of_le_of_eq (slice_bound hΨ hS (ε := 0) fun G => ?_) rfl
    set z := (P.pc j 0 G).1
    have e : Prod.mk G ⁻¹' S = {e | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e} :=
      rfl
    rw [e, ← (save_early ρ (P.dur j)).measure_preimage (show MeasurableSet
      {e | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e} from
        (hb z).2.2.compl).nullMeasurableSet]
    have e2 : early (P.dur j) ⁻¹' {e | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e} =
        {g | ¬ (P.kit j).blkGood P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 g} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [blkGood_early _ _ _ _ 0 (P.dur j) 0 g (by rw [zero_add]; rfl)]
    rw [e2, blk_good (P.kit j) P.v0 _ hc (hch j) (hwt j) (hG j (Nat.lt_succ_self j)) (P.nn j)]

/-- The probability of passing one test and failing the next is at most ε.
Both tests are centred at the remaining target displacement. -/
theorem pc_step (j : ℕ) {θ θ' a a' : ℝ} {ε : ℝ≥0∞}
    (hε : ∀ d : ℤ, |(d : ℝ) - a| ≤ θ →
      ρ {g | θ' < |(d : ℝ) - a' - ((P.kit j).blk P.v0 (P.typ j d) (P.nn j) 0 0 g).1|} ≤ ε) :
    ρ {g | |(P.x : ℝ) - a - (P.pc j 0 (late (P.dur j) g)).1| ≤ θ ∧
      θ' < |(P.x : ℝ) - a' - (P.pc (j + 1) 0 g).1|} ≤ ε := by
  have hm := pc_meas P hch hwt j 0
  have hΨ := pc_skew P hc hch hwt j
  have hb := fun (z : ℤ) =>
    blk_meas (P.kit j) P.v0 (P.typ j (P.x - z)) (hch j) (hwt j) (P.nn j) 0 0
  set S : Set (Film × Film) := {p | |(P.x : ℝ) - a - (P.pc j 0 p.1).1| ≤ θ ∧
    θ' < |(P.x : ℝ) - a' - ((P.pc j 0 p.1).1 +
      ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).1 : ℤ)|}
  have hKr : Measurable fun p : Film × Film => ((P.pc j 0 p.1).1 : ℝ) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hm.1.comp measurable_fst)
  have m1 : Measurable fun p : Film × Film => |(P.x : ℝ) - a - (P.pc j 0 p.1).1| :=
    continuous_abs.measurable.comp (measurable_const.sub hKr)
  have m2 : Measurable fun p : Film × Film => |(P.x : ℝ) - a' - ((P.pc j 0 p.1).1 +
      ((P.kit j).blk P.v0 (P.typ j (P.x - (P.pc j 0 p.1).1)) (P.nn j) 0 0 p.2).1 : ℤ)| :=
    continuous_abs.measurable.comp (measurable_const.sub
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (meas_dep (K := fun p : Film × Film => (P.pc j 0 p.1).1) (hm.1.comp measurable_fst)
          (F := fun z p => z + ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 p.2).1)
          fun z => measurable_const.add ((hb z).1.comp measurable_snd))))
  have hS : MeasurableSet S := (measurableSet_le m1 measurable_const).inter
    (measurableSet_lt measurable_const m2)
  have he : {g | |(P.x : ℝ) - a - (P.pc j 0 (late (P.dur j) g)).1| ≤ θ ∧
      θ' < |(P.x : ℝ) - a' - (P.pc (j + 1) 0 g).1|} =
      (fun g => (late (P.dur j) g, roll (-(P.pc j 0 (late (P.dur j) g)).1)
        (early (P.dur j) g))) ⁻¹' S := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, pc_succ_zero]
  rw [he]
  refine slice_bound hΨ hS fun G => ?_
  set z := (P.pc j 0 G).1
  by_cases hz : |(P.x : ℝ) - a - z| ≤ θ
  · have e : Prod.mk G ⁻¹' S =
        {e | θ' < |((P.x - z : ℤ) : ℝ) - a' -
          ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).1|} := by
      ext e
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, z]
      push_cast
      constructor
      · rintro ⟨-, h⟩; convert h using 2; ring
      · intro h; exact ⟨hz, by convert h using 2; ring⟩
    have m3 : Measurable fun e => |((P.x - z : ℤ) : ℝ) - a' -
        ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).1| :=
      continuous_abs.measurable.comp (measurable_const.sub
        ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hb z).1))
    rw [e, ← (save_early ρ (P.dur j)).measure_preimage
      (measurableSet_lt measurable_const m3).nullMeasurableSet]
    have e2 : early (P.dur j) ⁻¹' {e | θ' < |((P.x - z : ℤ) : ℝ) - a' -
          ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 e).1|} =
        {g | θ' < |((P.x - z : ℤ) : ℝ) - a' -
          ((P.kit j).blk P.v0 (P.typ j (P.x - z)) (P.nn j) 0 0 g).1|} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [blk_early _ _ _ _ 0 (P.dur j) 0 g (by rw [zero_add]; rfl)]
    rw [e2]
    exact hε (P.x - z) (by push_cast; convert hz using 2; ring)
  · have e : Prod.mk G ⁻¹' S = ∅ := by
      ext e
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h; exact absurd h hz
    rw [e, measure_empty]; exact bot_le

end Chain

end TetrominoDeposition.Sh.ChordEdge.Joining
