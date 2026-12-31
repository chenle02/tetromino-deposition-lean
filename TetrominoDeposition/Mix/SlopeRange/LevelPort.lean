/-
One levelBad event (and the extra early-window depth tests needed to read its early scores
from a box) as a measurable `boxInput` test family, with a.e. equivalence on `X.law`.
Slope and mean centres are given as parameters (`sp`, `mn`) equal to `X.speed` and `X.mean`,
so the test can be chosen from the fraction before the space and diagram.
Also includes `rise_order_nonneg` (the `0 ≤ S * Δ` form of `PlainSpace.rise_order`).
-/

module

public import TetrominoDeposition.Mix.SlopeRange.LevelBox
public import TetrominoDeposition.Mix.SlopeRange.BoxTestAssembly
public import TetrominoDeposition.Mix.PlainSpace.Level

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000


namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)
open TetrominoDeposition.Mix.PlainSpace (levelBad levelBad_tail)

universe v

def lateScoreSpecs (aS rS : Time) (S : ℝ) (i : ℤ) (w β z ε : ℝ) (sp : ℝ → ℝ) : Finset ScoreSpec :=
  ({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)).image
    fun p => ⟨aS, rS, p.1, p.2, S * sp p.1, ε⟩

def earlyScoreSpecs (aT rE : Time) (T S : ℝ) (i : ℤ) (w z ε : ℝ) (mn : ℝ → ℝ → ℝ) : Finset ScoreSpec :=
  (({w, z} : Finset ℝ) ×ˢ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).image
    fun p => ⟨aT, rE, p.1, p.2, mn (T - S) p.1, ε⟩

def lateDepthSpecs (aS rS : Time) (S : ℝ) (i : ℤ) : Finset DepthSpec :=
  ({i, i + 1} : Finset ℤ).image fun j => ⟨aS, rS, j, 24 * S⟩

def earlyDepthSpecs (aT rE : Time) (S L : ℝ) (i : ℤ) : Finset DepthSpec :=
  (Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).image fun y => ⟨aT, rE, y, L⟩

def levelBoxFamily (ρ : ℝ) (Z : Set ℤ) (aS rS aT rE : Graphical.Time) (S T : ℝ) (i : ℤ)
    (w β z ε : ℝ) (sp : ℝ → ℝ) (mn : ℝ → ℝ → ℝ) (L : ℝ) : Set (Z → Time → ℕ × ℝ) :=
  familyBoxSet ρ Z
    (lateScoreSpecs aS rS S i w β z ε sp ∪ earlyScoreSpecs aT rE T S i w z ε mn)
    (lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i)

lemma levelSpecs_measurable (ρ : ℝ) (Z : Set ℤ) (aS rS aT rE : Graphical.Time) (_tS tT S : ℝ)
    (i : ℤ) (w β z ε : ℝ) (sp : ℝ → ℝ) (mn : ℝ → ℝ → ℝ) (L : ℝ) :
    MeasurableSet (familyBoxSet ρ Z
      (lateScoreSpecs aS rS S i w β z ε sp ∪ earlyScoreSpecs aT rE tT S i w z ε mn)
      (lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i)) :=
  familyBox_measurable _ _ _ _

/-- Reach tail on any window with start `a ≥ 0`, duration `p ≥ 0` and reach `L`. -/
lemma reach_tail_at {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {a p L : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hL : 12 * (1 + p) ≤ L) (y : ℤ) :
    X.law.real {ω | ∃ x q, X.HasScore a p 0 x y ω q ∧ L < |(x : ℝ) - y|} ≤
      3 * Real.exp (-(1 / 2) * L) := by
  have h := LocalMotion.start_law X ha hp y {x : ℤ | L < |(x : ℝ)|}
  simp only [mem_ofPred_eq, Int.cast_sub] at h
  rw [h]
  refine (measureReal_mono ?_).trans (reach_tail X hp hL)
  rintro ω ⟨x, q, hx, hz⟩
  exact ⟨x, q, hx, Or.inl hz⟩

/-- Membership in the box level family equals, almost surely, `levelBad` union the extra
early depth failures. Parameters `sp, mn` equal `X.speed, X.mean` on this diagram. -/
theorem levelBox_iff {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ρ : ℝ} {Z : Set ℤ} {Aout Bout aS rS aT rE : Graphical.Time}
    {t S T : ℝ} {i : ℤ} {w β z ε : ℝ} {sp : ℝ → ℝ} {mn : ℝ → ℝ → ℝ} {L : ℝ}
    (hρ : X.d = ρ) (hspX : X.speed = sp) (hmnX : ∀ p u, X.mean p u = mn p u)
    (haS : (↑aS : ℝ) = t - S) (hrS : (↑rS : ℝ) = S)
    (haT : (↑aT : ℝ) = t - T) (hrE : (↑rE : ℝ) = T - S)
    (hAaS : Aout ≤ aS) (hAaT : Aout ≤ aT)
    (hBaS : aS + rS ≤ Bout) (hBaT : aT + rE ≤ Bout)
    (_hSL : 0 ≤ S) (_hTt : T ≤ t) (_hST : S ≤ T)
    (hL24 : 0 ≤ 24 * S) (hLL : 0 ≤ L)
    (hZfar : ∀ j ∈ ({i, i + 1} : Finset ℤ), ∀ z : ℤ,
      |z - j| ≤ ((reachD (24 * S) : ℕ) : ℤ) → z ∈ Z)
    (hZearly : ∀ y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋), ∀ z : ℤ,
      |z - y| ≤ ((reachD L : ℕ) : ℤ) → z ∈ Z) :
    ∀ᵐ ω ∂X.law, (boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈
        levelBoxFamily ρ Z aS rS aT rE S T i w β z ε sp mn L) ↔
      ω ∈ (levelBad X t S T i w β z ε ∪
        ⋃ y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
          {ω | ∃ x q, X.HasScore (t - T) (T - S) 0 x y ω q ∧ L < |(x : ℝ) - y|}) := by
  have hsa : ∀ s ∈ lateScoreSpecs aS rS S i w β z ε sp ∪
      earlyScoreSpecs aT rE T S i w z ε mn, Aout ≤ s.a := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h; exact hAaS
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h; exact hAaT
  have hsb : ∀ s ∈ lateScoreSpecs aS rS S i w β z ε sp ∪
      earlyScoreSpecs aT rE T S i w z ε mn, s.a + s.r ≤ Bout := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h; exact hBaS
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h; exact hBaT
  have hda : ∀ d ∈ lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i, Aout ≤ d.a := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h; exact hAaS
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h; exact hAaT
  have hdb : ∀ d ∈ lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i, d.a + d.r ≤ Bout := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h; exact hBaS
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h; exact hBaT
  have hdL : ∀ d ∈ lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i, 0 ≤ d.L := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h; exact hL24
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h; exact hLL
  have hdZ : ∀ d ∈ lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i,
      ∀ z : ℤ, |z - d.y| ≤ ((reachD d.L : ℕ) : ℤ) → z ∈ Z := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact hZfar j (by simpa using hj)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact hZearly y (by simpa using hy)
  have hcov : ∀ s ∈ lateScoreSpecs aS rS S i w β z ε sp ∪
      earlyScoreSpecs aT rE T S i w z ε mn, ∃ d ∈ lateDepthSpecs aS rS S i ∪
      earlyDepthSpecs aT rE S L i, d.a = s.a ∧ d.r = s.r ∧ d.y = s.y := by
    intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      have hyi : p.2 ∈ ({i, i + 1} : Finset ℤ) := by
        rcases hp with h | h | h | h <;> simp [h]
      refine ⟨⟨aS, rS, p.2, 24 * S⟩,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, hyi, rfl⟩), rfl, rfl, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      have hy : p.2 ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋) := (Finset.mem_product.mp hp).2
      exact ⟨⟨aT, rE, p.2, L⟩,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2, hy, rfl⟩), rfl, rfl, rfl⟩
  have hL_eq : (⋃ s ∈ lateScoreSpecs aS rS S i w β z ε sp ∪
        earlyScoreSpecs aT rE T S i w z ε mn,
        {ω | s.ε < |X.score (↑s.a) (↑s.r) s.u s.y ω - s.c|}) =
      ((⋃ p ∈ ({(w, i + 1), (β, i + 1), (β, i), (z, i)} : Finset (ℝ × ℤ)),
        {ω | ε < |X.score (t - S) S p.1 p.2 ω - S * sp p.1|}) ∪
      (⋃ p ∈ ({w, z} : Finset ℝ) ×ˢ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
        {ω | ε < |X.score (t - T) (T - S) p.1 p.2 ω - mn (T - S) p.1|})) := by
    rw [Finset.set_biUnion_union]
    refine congrArg₂ Set.union ?_ ?_
    · unfold lateScoreSpecs
      rw [Finset.set_biUnion_finset_image]
      simp only [haS, hrS]
    · unfold earlyScoreSpecs
      rw [Finset.set_biUnion_finset_image]
      simp only [haT, hrE]
  have hD_eq : (⋃ d ∈ lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i,
        {ω | ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|}) =
      ((⋃ j ∈ ({i, i + 1} : Finset ℤ),
        {ω | ∃ x q, X.HasScore (t - S) S 0 x j ω q ∧ 24 * S < |(x : ℝ) - j|}) ∪
      (⋃ y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
        {ω | ∃ x q, X.HasScore (t - T) (T - S) 0 x y ω q ∧ L < |(x : ℝ) - y|})) := by
    rw [Finset.set_biUnion_union]
    refine congrArg₂ Set.union ?_ ?_
    · unfold lateDepthSpecs
      rw [Finset.set_biUnion_finset_image]
      simp only [haS, hrS]
    · unfold earlyDepthSpecs
      rw [Finset.set_biUnion_finset_image]
      simp only [haT, hrE]
  have hset : ((⋃ s ∈ lateScoreSpecs aS rS S i w β z ε sp ∪
        earlyScoreSpecs aT rE T S i w z ε mn,
        {ω | s.ε < |X.score (↑s.a) (↑s.r) s.u s.y ω - s.c|}) ∪
      (⋃ d ∈ lateDepthSpecs aS rS S i ∪ earlyDepthSpecs aT rE S L i,
        {ω | ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|})) =
      (levelBad X t S T i w β z ε ∪
        ⋃ y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
          {ω | ∃ x q, X.HasScore (t - T) (T - S) 0 x y ω q ∧ L < |(x : ℝ) - y|}) := by
    rw [hL_eq, hD_eq]
    unfold TetrominoDeposition.Mix.PlainSpace.levelBad
    simp only [hspX, hmnX]
    ext ω
    simp only [mem_union]
    tauto
  filter_upwards [familyBox_iff hρ hsa hsb hda hdb hdL hdZ hcov] with ω hω
  exact hω.trans (by rw [hset])

/-- Probability bound on the box level test: `levelBad_tail` plus the extra early depth
tail union. -/
theorem levelBox_tail_bound {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ρ : ℝ} {Z : Set ℤ} {Aout Bout aS rS aT rE : Graphical.Time}
    {t S T Dp : ℝ} {i : ℤ} {w β z Δ : ℝ} {sp : ℝ → ℝ} {mn : ℝ → ℝ → ℝ} {L : ℝ}
    {A c : ℝ}
    (hρ : X.d = ρ) (hspX : X.speed = sp) (hmnX : ∀ p u, X.mean p u = mn p u)
    (haS : (↑aS : ℝ) = t - S) (hrS : (↑rS : ℝ) = S)
    (haT : (↑aT : ℝ) = t - T) (hrE : (↑rE : ℝ) = T - S)
    (hAaS : Aout ≤ aS) (hAaT : Aout ≤ aT)
    (hBaS : aS + rS ≤ Bout) (hBaT : aT + rE ≤ Bout)
    (hSL : 0 ≤ S) (hTt : T ≤ t) (hST : S ≤ T)
    (hL24 : 0 ≤ 24 * S) (hLL : 0 ≤ L)
    (hZfar : ∀ j ∈ ({i, i + 1} : Finset ℤ), ∀ z : ℤ,
      |z - j| ≤ ((reachD (24 * S) : ℕ) : ℤ) → z ∈ Z)
    (hZearly : ∀ y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋), ∀ z : ℤ,
      |z - y| ≤ ((reachD L : ℕ) : ℤ) → z ∈ Z)
    (hBadTail : X.law.real (levelBad X t S T i w β z (S * Δ / 16)) ≤
      400 * (2 + S) ^ A * Real.exp (-(c * (S * Δ ^ 2 / Dp))))
    (hLreach : 12 * (1 + (T - S)) ≤ L) :
    X.law.real {ω | boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈
        levelBoxFamily ρ Z aS rS aT rE S T i w β z (S * Δ / 16) sp mn L} ≤
      400 * (2 + S) ^ A * Real.exp (-(c * (S * Δ ^ 2 / Dp))) +
        (48 * S + 3) * (3 * Real.exp (-(1 / 2) * L)) := by
  have hiff := levelBox_iff (X := X) (i := i) (w := w) (β := β) (z := z) (ε := S * Δ / 16)
    (L := L) hρ hspX hmnX haS hrS haT hrE hAaS hAaT hBaS hBaT
    hSL hTt hST hL24 hLL hZfar hZearly
  have hcongr : X.law.real {ω | boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈
        levelBoxFamily ρ Z aS rS aT rE S T i w β z (S * Δ / 16) sp mn L} =
      X.law.real (levelBad X t S T i w β z (S * Δ / 16) ∪
        ⋃ y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
          {ω | ∃ x q, X.HasScore (t - T) (T - S) 0 x y ω q ∧ L < |(x : ℝ) - y|}) := by
    refine measureReal_congr ?_
    filter_upwards [hiff] with ω hω
    exact hω
  rw [hcongr]
  have hextra : X.law.real (⋃ y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋),
      {ω | ∃ x q, X.HasScore (t - T) (T - S) 0 x y ω q ∧ L < |(x : ℝ) - y|}) ≤
      (48 * S + 3) * (3 * Real.exp (-(1 / 2) * L)) := by
    have ha : (0 : ℝ) ≤ t - T := by linarith
    have hp : (0 : ℝ) ≤ T - S := by linarith
    have hEach := fun y (_ : y ∈ Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)) =>
      reach_tail_at X ha hp hLreach y
    have hU := real_biUnion_le X.law (Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋))
      (fun y => {ω | ∃ x q, X.HasScore (t - T) (T - S) 0 x y ω q ∧ L < |(x : ℝ) - y|})
      (q := 3 * Real.exp (-(1 / 2) * L)) hEach
    have h2 : ((Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).card : ℝ) ≤ 48 * S + 3 := by
      have hf : 0 ≤ ⌊24 * S + 1⌋ := Int.floor_nonneg.2 (by positivity)
      have e : ((Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).card : ℤ) =
          2 * ⌊24 * S + 1⌋ + 1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
      have e' : ((Finset.Icc (i - ⌊24 * S + 1⌋) (i + ⌊24 * S + 1⌋)).card : ℝ) =
          2 * (⌊24 * S + 1⌋ : ℝ) + 1 := by exact_mod_cast e
      rw [e']
      linarith [Int.floor_le (24 * S + 1)]
    exact hU.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  exact (measureReal_union_le _ _).trans (add_le_add hBadTail hextra)

end TetrominoDeposition.Mix.SlopeRange


namespace TetrominoDeposition.Mix.SlopeRange
lemma levelBoxFamily_measurable (ρ : ℝ) (Z : Set ℤ) (aS rS aT rE : Graphical.Time) (S T : ℝ) (i : ℤ)
    (w β z ε : ℝ) (sp : ℝ → ℝ) (mn : ℝ → ℝ → ℝ) (L : ℝ) :
    MeasurableSet (levelBoxFamily ρ Z aS rS aT rE S T i w β z ε sp mn L) :=
  familyBox_measurable _ _ _ _
end TetrominoDeposition.Mix.SlopeRange
