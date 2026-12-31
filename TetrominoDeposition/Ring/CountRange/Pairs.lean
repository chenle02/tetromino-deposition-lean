/-
Le Chen. The all-pairs event at a fixed count. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CountRange.Moment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.CountRange

open Graphical Passages

attribute [local instance] Lift.wordSpace Lift.wordSingleton

universe u

variable {L : ℕ} [NeZero L]

/-- The upper extreme fails: some pair has a passage above h + E. -/
def upFail (w : List (Letter L)) (h E : ℝ) : Prop :=
  ∃ x y : ZMod L, ∃ k : ℤ, passage w y x = ↑k ∧ h + E < k

/-- The lower extreme fails: some pair has no passage, or one below h − E. -/
def lowFail (w : List (Letter L)) (h E : ℝ) : Prop :=
  ∃ x y : ZMod L, ∀ k : ℤ, passage w y x = ↑k → (k : ℝ) < h - E

omit [NeZero L] in
/-- The all-pairs event fails exactly when one of the two extremes fails. -/
lemma not_allPairs (w : List (Letter L)) (h E : ℝ) :
    ¬ allPairs w h E ↔ upFail w h E ∨ lowFail w h E := by
  constructor
  · intro hn
    by_contra hc
    apply hn
    intro x y
    have hl : ¬ ∀ k : ℤ, passage w y x = ↑k → (k : ℝ) < h - E :=
      fun hl => hc (Or.inr ⟨x, y, hl⟩)
    push Not at hl
    obtain ⟨k, hk, hlo⟩ := hl
    have hup : ¬ h + E < k := fun hlt => hc (Or.inl ⟨x, y, k, hk, hlt⟩)
    exact ⟨k, hk, abs_le.mpr ⟨by linarith, by linarith [not_lt.mp hup]⟩⟩
  · rintro (⟨x, y, k, hk, hlt⟩ | ⟨x, y, hl⟩) ha
    · obtain ⟨k', hk', hb⟩ := ha x y
      rw [hk] at hk'
      obtain rfl := WithBot.coe_inj.mp hk'
      linarith [(abs_le.mp hb).2]
    · obtain ⟨k', hk', hb⟩ := ha x y
      linarith [(abs_le.mp hb).1, hl k' hk']

lemma upFail_append {w : List (Letter L)} (u : List (Letter L)) {h E : ℝ}
    (hf : upFail w h E) : upFail (w ++ u) h E := by
  obtain ⟨x, y, k, hk, hlt⟩ := hf
  have hle := passage_le_append w u y x
  rw [hk] at hle
  obtain ⟨k', hk', hkk⟩ := WithBot.coe_le_iff.mp hle
  have : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  exact ⟨x, y, k', hk', by linarith⟩

lemma lowFail_of_append {w : List (Letter L)} (u : List (Letter L)) {h E : ℝ}
    (hf : lowFail (w ++ u) h E) : lowFail w h E := by
  obtain ⟨x, y, hl⟩ := hf
  refine ⟨x, y, fun k hk => ?_⟩
  have hle := passage_le_append w u y x
  rw [hk] at hle
  obtain ⟨k', hk', hkk⟩ := WithBot.coe_le_iff.mp hle
  have : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  linarith [hl k' hk']

lemma half_lt_ind {α : Type*} {A : Set α} {a : α} :
    (1/2 : ℝ) < A.indicator (fun _ => 1) a ↔ a ∈ A := by
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha]
    exact ⟨fun _ => ha, fun _ => by norm_num⟩
  · rw [Set.indicator_of_notMem ha]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h ha⟩

lemma neg_ind_lt {α : Type*} {A : Set α} {a : α} :
    -A.indicator (fun _ => (1:ℝ)) a < -1/2 ↔ a ∈ A := by
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha]
    exact ⟨fun _ => ha, fun _ => by norm_num⟩
  · rw [Set.indicator_of_notMem ha]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h ha⟩

/-- The upper failure only grows with the count. -/
lemma up_mono (z : ℕ → Letter L) (h E : ℝ) :
    Monotone fun j => {l : List (Letter L) | upFail l h E}.indicator (fun _ => (1:ℝ)) (pre z j) := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  dsimp only
  by_cases hu : upFail (pre z i) h E
  · have hu' : upFail (pre z (i+k)) h E := by rw [pre_add]; exact upFail_append _ hu
    rw [Set.indicator_of_mem (show pre z i ∈ {l | upFail l h E} from hu),
      Set.indicator_of_mem (show pre z (i+k) ∈ {l | upFail l h E} from hu')]
  · rw [Set.indicator_of_notMem (show pre z i ∉ {l | upFail l h E} from hu)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The lower failure only shrinks with the count. -/
lemma lo_mono (z : ℕ → Letter L) (h E : ℝ) :
    Monotone fun j => -{l : List (Letter L) | lowFail l h E}.indicator (fun _ => (1:ℝ)) (pre z j) := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [neg_le_neg_iff]
  by_cases hl : lowFail (pre z (i+k)) h E
  · have hl' : lowFail (pre z i) h E := by rw [pre_add] at hl; exact lowFail_of_append _ hl
    rw [Set.indicator_of_mem (show pre z i ∈ {l | lowFail l h E} from hl'),
      Set.indicator_of_mem (show pre z (i+k) ∈ {l | lowFail l h E} from hl)]
  · rw [Set.indicator_of_notMem (show pre z (i+k) ∉ {l | lowFail l h E} from hl)]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- At a fixed count n, the first n letters of an IID stream fail the
all-pairs event with probability at most four times that of a clock
word whose law is that of the first Poisson(n) letters. -/
lemma pairs_at_count {α : unitInterval} {S : Type u} [MeasurableSpace S] {Q : Measure S}
    [IsProbabilityMeasure Q] {Z : S → ℕ → Letter L}
    (hZ : IID Q (letterLaw L (Cell.cellLaw α)) Z)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → List (Letter L)} (n : ℕ)
    (hw : PoissonEstimates.prefixLaw α P w ((n : NNReal) / L))
    (h E ε : ℝ) (hε : P.real {ω | ¬ allPairs (w ω) h E} ≤ ε) :
    Q.real {ξ | ¬ allPairs (pre (Z ξ) n) h E} ≤ 4 * ε := by
  obtain ⟨hZ', hN, hi⟩ := stream_pair hZ (n : NNReal)
  set Q' := Q.prod (poissonMeasure (n : NNReal))
  have hr : (L : NNReal) * ((n : NNReal) / L) = n := by
    have : (L : NNReal) ≠ 0 := by exact_mod_cast NeZero.ne L
    field_simp
  have hJ : HasLaw Prod.snd (poissonMeasure ((L : NNReal) * ((n : NNReal) / L))) Q' := by
    rw [hr]; exact hN
  have hid := hw (S × ℕ) Q' (fun p => Z p.1) hZ' Prod.snd measurable_snd hi hJ
  -- failure at the Poisson count has the clock word's probability
  have hfail : Q'.real {p : S × ℕ | ¬ allPairs (pre (Z p.1) p.2) h E} ≤ ε := by
    have he : Q'.real {p : S × ℕ | ¬ allPairs (pre (Z p.1) p.2) h E} =
        P.real {ω | ¬ allPairs (w ω) h E} := by
      simp only [measureReal_def]
      exact congrArg ENNReal.toReal
        (hid.measure_mem_eq (s := {l : List (Letter L) | ¬ allPairs l h E}) trivial)
    rw [he]; exact hε
  -- the two extremes along the stream
  let U : S × ℕ → ℕ → ℝ := fun p j =>
    {l : List (Letter L) | upFail l h E}.indicator (fun _ => (1:ℝ)) (pre (Z p.1) j)
  let D : S × ℕ → ℕ → ℝ := fun p j =>
    -{l : List (Letter L) | lowFail l h E}.indicator (fun _ => (1:ℝ)) (pre (Z p.1) j)
  have hiU : IndepFun Prod.snd U Q' :=
    hi.comp measurable_id (along_meas fun l => {l : List (Letter L) | upFail l h E}.indicator
      (fun _ => (1:ℝ)) l)
  have hiD : IndepFun Prod.snd D Q' :=
    hi.comp measurable_id (along_meas fun l => -{l : List (Letter L) | lowFail l h E}.indicator
      (fun _ => (1:ℝ)) l)
  have tU := (tails_le hN hiU (ae_of_all _ fun p => up_mono (Z p.1) h E) (1/2)).1
  have tD := (tails_le hN hiD (ae_of_all _ fun p => lo_mono (Z p.1) h E) (-1/2)).2
  have sU : {p : S × ℕ | 1/2 < U p p.2} ⊆ {p | ¬ allPairs (pre (Z p.1) p.2) h E} :=
    fun p hp => (not_allPairs _ h E).mpr (Or.inl (half_lt_ind.mp hp))
  have sD : {p : S × ℕ | D p p.2 < -1/2} ⊆ {p | ¬ allPairs (pre (Z p.1) p.2) h E} :=
    fun p hp => (not_allPairs _ h E).mpr (Or.inr (neg_ind_lt.mp hp))
  have sn : {p : S × ℕ | ¬ allPairs (pre (Z p.1) n) h E} ⊆
      {p | 1/2 < U p n} ∪ {p | D p n < -1/2} := by
    intro p hp
    rcases (not_allPairs _ h E).mp hp with hu | hl
    · exact Or.inl (half_lt_ind.mpr hu)
    · exact Or.inr (neg_ind_lt.mpr hl)
  -- back to Q
  have ms : MeasurableSet {ξ : S | ¬ allPairs (pre (Z ξ) n) h E} := by
    have := ((pre_meas (L := L) n).comp hZ.1)
      (show MeasurableSet {l : List (Letter L) | ¬ allPairs l h E} from trivial)
    exact this
  have back : Q.real {ξ | ¬ allPairs (pre (Z ξ) n) h E} =
      Q'.real {p : S × ℕ | ¬ allPairs (pre (Z p.1) n) h E} := by
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal
      ((measurePreserving_fst (μ := Q) (ν := poissonMeasure (n : NNReal))).measure_preimage
        ms.nullMeasurableSet).symm
  calc Q.real {ξ | ¬ allPairs (pre (Z ξ) n) h E}
      = Q'.real {p : S × ℕ | ¬ allPairs (pre (Z p.1) n) h E} := back
    _ ≤ Q'.real ({p | 1/2 < U p n} ∪ {p | D p n < -1/2}) := measureReal_mono sn
    _ ≤ Q'.real {p | 1/2 < U p n} + Q'.real {p | D p n < -1/2} := measureReal_union_le _ _
    _ ≤ 2 * Q'.real {p : S × ℕ | 1/2 < U p p.2} + 2 * Q'.real {p : S × ℕ | D p p.2 < -1/2} :=
        add_le_add tU tD
    _ ≤ 2 * ε + 2 * ε := by
        gcongr
        · exact (measureReal_mono sU).trans hfail
        · exact (measureReal_mono sD).trans hfail
    _ = 4 * ε := by ring

end TetrominoDeposition.Ring.CountRange
