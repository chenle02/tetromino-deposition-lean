/-
Le Chen. FixedTests step 2, the mean: 0 ≤ s v − E H_s(0) ≤ C ε D + C_ε B. Book, Chapter 15
("The mean" in the proof of L:fixed-penalty). Part of `FixedTestsSecond`
(FixedTestsSecondTarget.lean).

Proved here:
* `mean_lower`: E S_s ≤ s v(0) for the flat score at zero (any age);
* `split`: for any profile X and any realization with good clocks, the height from X at zero
  is at most Φ_ε(X) + (1 − ε) H_s(0) + ε G_s, where Φ_ε(X) = sup_x (X x − ε|x|/(2B)) and G_s
  is the larger of the two tilted scores at slopes ±1/(2B) (book, by convexity in ε);
* `coupling`: integrated over P ⊗ σ with the mean-current clause of
  `StationaryRoughness`, s v₀ ≤ E Φ_ε + (1 − ε) E S_s + ε E G_s;
* `gap`: the arithmetic giving s v − E S_s ≤ 2 (a + ε b) from E Φ_ε ≤ a and
  E G_s ≤ s v + b, for ε ≤ 1/2.

Not proved here (the next modules): E Φ_ε ≤ C_ε B under σ (book, annuli and
E:fixed-oscillation) and E G_s ≤ s v + C D (book, the path bound at threshold z D from
`PhysicalAllowance`). They enter `gap` as hypotheses, not as holes.
-/
module

public import TetrominoDeposition.Cell.FixedTestsSecondTarget
public import TetrominoDeposition.Cell.FixedTailsTilt
public import TetrominoDeposition.Cell.RealMaximum
public import TetrominoDeposition.Cell.MeanHinge
public import TetrominoDeposition.Cell.RealMeanBound

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.FixedSecond

open Graphical Endgame FixedTails

/-- Φ_ε(X): the supremum of the profile less the penalty ε|x|/(2B). -/
def penalized (B ε : ℝ) (X : Profile ℝ) : ℝ :=
  ⨆ x : ℤ, (X x - ε * |(x:ℝ)| / (2*B))

/-- G_s at one realization: the larger of the two tilted scores at ±1/(2B). -/
def tiltMax (n : Counts) (m : Marks) (s : Time) (B : ℝ) : ℝ :=
  max (lineScore n m 0 (initialWindow s) .output (1/(2*B)))
    (lineScore n m 0 (initialWindow s) .output (-(1/(2*B))))

/-- A route's reward plus its displacement penalty |x|/(2B) is at most G_s. -/
lemma route_tilt {n : Counts} {m : Marks} {s : Time} {p : Trail} (hn : good n)
    (hp : p ∈ routes n m 0 s 0) {B : ℝ} (hB : 0 < B) :
    (p.2.2:ℝ) + |(p.2.1:ℝ)| / (2*B) ≤ tiltMax n m s B := by
  have h1 := route_le hn hp (1/(2*B))
  have h2 := route_le hn hp (-(1/(2*B)))
  simp only [Int.cast_zero, sub_zero] at h1 h2
  unfold tiltMax
  rcases le_total 0 (p.2.1:ℝ) with hx | hx
  · rw [abs_of_nonneg hx]
    refine le_trans (le_of_eq ?_) (h1.trans (le_max_left _ _))
    field_simp
  · rw [abs_of_nonpos hx]
    refine le_trans (le_of_eq ?_) (h2.trans (le_max_right _ _))
    field_simp

/-- Pathwise, for any profile X: the height from X at zero is at most Φ_ε(X) + (1 − ε)·H_s(0) +
ε·G_s. -/
lemma split {n : Counts} (hn : good n) (b : Bits) (s : Time) (X : Profile ℝ)
    {B ε : ℝ} (hB : 0 < B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hX : BddAbove (range fun x : ℤ => X x - ε * |(x:ℝ)| / (2*B))) :
    height n b s 0 X ≤ penalized B ε X + (1 - ε) * height n b s 0 0 +
      ε * tiltMax n (marks b) s B := by
  obtain ⟨p, hp, he⟩ := (profile_max (s:=0) (t:=s) (y:=0) (b:=marks b) hn X).1
  have hH : offer 0 p ≤ height n b s 0 0 :=
    (profile_max (s:=0) (t:=s) (y:=0) (b:=marks b) hn 0).2 ⟨p, hp, rfl⟩
  change (0:ℝ) + (p.2.2:ℝ) ≤ _ at hH
  have hT := route_tilt hn hp hB
  have hP : X p.2.1 - ε * |(p.2.1:ℝ)| / (2*B) ≤ penalized B ε X := le_ciSup hX p.2.1
  have hHX : height n b s 0 X = X p.2.1 + (p.2.2:ℝ) := he.symm
  rw [hHX]
  have e : X p.2.1 + (p.2.2:ℝ) = (X p.2.1 - ε * |(p.2.1:ℝ)| / (2*B)) +
      (1 - ε) * (p.2.2:ℝ) + ε * ((p.2.2:ℝ) + |(p.2.1:ℝ)| / (2*B)) := by ring
  rw [e]
  have h1 : (1 - ε) * (p.2.2:ℝ) ≤ (1 - ε) * height n b s 0 0 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : ε * ((p.2.2:ℝ) + |(p.2.1:ℝ)| / (2*B)) ≤ ε * tiltMax n (marks b) s B :=
    mul_le_mul_of_nonneg_left hT hε0
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The flat score at zero, S_s. -/
abbrev flat (N : Ω → Counts) (M : Ω → Bits) (s : Time) : Ω → ℝ :=
  scoreFromZero N (marks ∘ M) .output 0 0 s

/-- G_s as a random variable. -/
abbrev tilt (N : Ω → Counts) (M : Ω → Bits) (s : Time) (B : ℝ) : Ω → ℝ :=
  fun ω => tiltMax (N ω) (marks (M ω)) s B

lemma tilt_int (hm : MarkedClocks α P N M) (s : Time) (B : ℝ) : Integrable (tilt N M s B) P :=
  (Competition.score_int hm s 0 (1/(2*B))).sup (Competition.score_int hm s 0 (-(1/(2*B))))

/-- 0 ≤ s v − E S_s at every age. -/
lemma mean_lower (hm : MarkedClocks α P N M) (s : Time) :
    ∫ ω, flat N M s ω ∂P ≤ (s:ℝ) * velocity P N (marks ∘ M) 0 := by
  have h := mean_below_speed (cell_inputs hm) .output 0 0 s
  change ∫ ω, flat N M s ω ∂P ≤ velocity P N (marks ∘ M) 0 * s at h
  linarith

/-- before the two estimates: integrate `split` over P ⊗ σ, using the mean-current clause of
`StationaryRoughness` at site 0 and the pinning X 0 = 0. -/
lemma coupling (hm : MarkedClocks α P N M) {σ : Measure (Profile ℝ)}
    [IsProbabilityMeasure σ] (s : Time) {v₀ : ℝ}
    (hσ0 : ∀ᵐ X ∂σ, X 0 = 0)
    (hint : Integrable (fun p : Ω × Profile ℝ => height (N p.1) (M p.1) s 0 p.2 - p.2 0)
      (P.prod σ))
    (hmean : (∫ p, (height (N p.1) (M p.1) s 0 p.2 - p.2 0) ∂P.prod σ) = (s:ℝ) * v₀)
    {B ε : ℝ} (hB : 0 < B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hbdd : ∀ᵐ X ∂σ, BddAbove (range fun x : ℤ => X x - ε * |(x:ℝ)| / (2*B)))
    (hΦ : Integrable (penalized B ε) σ) :
    (s:ℝ) * v₀ ≤ ∫ X, penalized B ε X ∂σ + (1 - ε) * ∫ ω, flat N M s ω ∂P +
      ε * ∫ ω, tilt N M s B ω ∂P := by
  let R : Ω × Profile ℝ → ℝ := fun p =>
    penalized B ε p.2 + ((1 - ε) * flat N M s p.1 + ε * tilt N M s B p.1)
  have iΦ : Integrable (fun p : Ω × Profile ℝ => penalized B ε p.2) (P.prod σ) :=
    hΦ.comp_snd P
  have iF : Integrable (fun p : Ω × Profile ℝ =>
      (1 - ε) * flat N M s p.1 + ε * tilt N M s B p.1) (P.prod σ) :=
    (((Competition.score_int hm s 0 0).const_mul (1 - ε)).add
      ((tilt_int hm s B).const_mul ε)).comp_fst σ
  have iR : Integrable R (P.prod σ) := iΦ.add iF
  have hae : ∀ᵐ p ∂P.prod σ,
      height (N p.1) (M p.1) s 0 p.2 - p.2 0 ≤ R p := by
    have h1 : ∀ᵐ p ∂P.prod σ, good (N p.1) ∧ exactDepth (N p.1) :=
      Measure.quasiMeasurePreserving_fst.ae (search_event hm.1)
    have h2 : ∀ᵐ p ∂P.prod σ, p.2 0 = 0 ∧
        BddAbove (range fun x : ℤ => p.2 x - ε * |(x:ℝ)| / (2*B)) :=
      Measure.quasiMeasurePreserving_snd.ae (hσ0.and hbdd)
    filter_upwards [h1, h2] with p hg hx
    have hs := split hg.1 (M p.1) s p.2 hB hε0 hε1 hx.2
    have hid : flat N M s p.1 = height (N p.1) (M p.1) s 0 0 :=
      flat_window hg.1 (marks (M p.1)) (initialWindow s) 0
    simp only [R, hid, hx.1, sub_zero]
    linarith
  have hle := integral_mono_ae hint iR hae
  rw [hmean] at hle
  have eR : ∫ p, R p ∂P.prod σ = ∫ X, penalized B ε X ∂σ +
      ((1 - ε) * ∫ ω, flat N M s ω ∂P + ε * ∫ ω, tilt N M s B ω ∂P) := by
    have e2 : ∫ p : Ω × Profile ℝ, ((1 - ε) * flat N M s p.1 + ε * tilt N M s B p.1)
        ∂P.prod σ = ∫ ω, ((1 - ε) * flat N M s ω + ε * tilt N M s B ω) ∂P := by
      simpa using integral_fun_fst (μ := P) (ν := σ)
        (fun ω => (1 - ε) * flat N M s ω + ε * tilt N M s B ω)
    simp only [R]
    rw [integral_add iΦ iF, integral_fun_snd, e2,
      integral_add ((Competition.score_int hm s 0 0).const_mul (1 - ε))
        ((tilt_int hm s B).const_mul ε), integral_const_mul, integral_const_mul]
    simp
  linarith

/-- the arithmetic. From the coupling inequality, E Φ_ε ≤ a and E G_s ≤ s v + b, with 0 ≤ ε ≤ 1/2
(no sign condition on a or b): 0 ≤ s v − E S_s ≤ 2 (a + ε b). -/
lemma gap {sv ES EΦ EG a b ε : ℝ} (hc : sv ≤ EΦ + (1 - ε) * ES + ε * EG)
    (hl : ES ≤ sv) (hΦ : EΦ ≤ a) (hG : EG ≤ sv + b)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2) :
    0 ≤ sv - ES ∧ sv - ES ≤ 2 * (a + ε * b) := by
  refine ⟨by linarith, ?_⟩
  have h1 : (1 - ε) * (sv - ES) ≤ a + ε * b := by nlinarith
  nlinarith

end TetrominoDeposition.Cell.FixedSecond
