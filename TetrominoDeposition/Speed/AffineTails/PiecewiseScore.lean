/-
Le Chen. Unit (iii) AffineTails: finite spatial cone for a finite output set `J`
and a fixed window right end `t`; finiteness of the corresponding ring times in
`(0, t]` on `regular` clocks; and constancy of uncentred window scores through
the measurable reader `lScoreR` (and hence of `passage`) between two real cut
positions `u1 <= u2` when no ring time of that finite set lies in `(u1, u2]`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.PassageConst
public import TetrominoDeposition.Speed.AffineTails.OneStop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

/-- Finite union of anchor intervals for `y ∈ J` covering all anchors used by
routes to outputs `y ∈ J` with length at most `scoreDepth` on `(0, t]`. -/
def coneAnchors (n : Counts) (t : Time) (J : Finset ℤ) : Finset ℤ :=
  J.biUnion (fun y =>
    Finset.Icc (y - (4 * (scoreDepth n y (initialWindow t) .output : ℤ) + 4)) (y + (4 * (scoreDepth n y (initialWindow t) .output : ℤ) + 4)))

lemma coneAnchors_mem {n : Counts} {t : Time} {J : Finset ℤ} {y a₀ : ℤ}
    (hy : y ∈ J) (ha : |a₀ - y| ≤ (4 * (scoreDepth n y (initialWindow t) .output : ℤ) + 4)) : a₀ ∈ coneAnchors n t J := by
  rw [coneAnchors, Finset.mem_biUnion]
  refine ⟨y, hy, ?_⟩
  rw [Finset.mem_Icc]
  rw [abs_le] at ha
  omega

/-- Real times of rings up to `t` on anchors in `coneAnchors n t J`. -/
def ringTimesSet (n : Counts) (t : Time) (J : Finset ℤ) : Set ℝ :=
  (fun t' : Time => (t' : ℝ)) '' {t' : Time | t' ≤ t ∧ ∃ a₀ ∈ coneAnchors n t J, ring n a₀ t'}

lemma ringTimesSet_finite {n : Counts} {t : Time} {J : Finset ℤ} (hreg : regular n) :
    (ringTimesSet n t J).Finite := by
  have hsub : {t' : Time | t' ≤ t ∧ ∃ a₀ ∈ coneAnchors n t J, ring n a₀ t'} ⊆
      ⋃ a₀ ∈ (coneAnchors n t J : Set ℤ), {t' : Time | t' ≤ t ∧ ring n a₀ t'} := by
    intro t' ht
    obtain ⟨htle, a₀, haA, hring⟩ := ht
    exact Set.mem_biUnion haA ⟨htle, hring⟩
  have hfin : {t' : Time | t' ≤ t ∧ ∃ a₀ ∈ coneAnchors n t J, ring n a₀ t'}.Finite := by
    apply Set.Finite.subset _ hsub
    exact Set.Finite.biUnion (coneAnchors n t J).finite_toSet (fun a₀ _ => (hreg a₀).2.2.2.1 t)
  exact hfin.image (fun t' : Time => (t' : ℝ))

section Scores
variable {S : Type*} [MeasurableSpace S] {P : Measure S} {N : S → Counts} {B : S → Bits}

/-- Uncentred lineScore through the reader (first term of `wScoreR`). -/
def lScoreR (_P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u _ν θ : ℝ) (y : ℤ) (w : Window) (ω : S) : ℝ :=
  (readField read N B ω y w .output (u + θ)).1

lemma lScoreR_eq_lineScore {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (y : ℤ) (w : Window) (ω : S) (hn : good (N ω)) (he : exactDepth (N ω)) :
    lScoreR P N B read u ν θ y w ω = lineScore (N ω) (marks (B ω)) y w .output (u + θ) := by
  unfold lScoreR readField
  rw [hread_eq _ hn he]
  rfl

lemma wScoreR_eq_lScoreR_sub {read : Counts × Marks → ScoreField}
    (u ν θ : ℝ) (y : ℤ) (w : Window) (ω : S) :
    wScoreR P N B read u ν θ y w ω = lScoreR P N B read u ν θ y w ω -
      ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ) := by
  rfl

/-- `passage` equality for all inputs `x` and all `y ∈ J` between two real cut
positions `u1 <= u2` in `[0, t]` with no cone ring times in `(u1, u2]`. -/
lemma passage_eq_all_of_no_ring (he : exactDepth n) (_hreg : regular n)
    {t : Time} {J : Finset ℤ} {u1 u2 : ℝ}
    (hu10 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu2t : u2 ≤ (t : ℝ))
    (hno : ∀ r ∈ ringTimesSet n t J, ¬ (u1 < r ∧ r ≤ u2)) :
    ∀ (x : ℤ) (y : ℤ), y ∈ J →
      passage n b (Real.toNNReal u1) t x y = passage n b (Real.toNNReal u2) t x y := by
  have hu20 : 0 ≤ u2 := le_trans hu10 hu12
  have hc12 : (Real.toNNReal u1 : Time) ≤ Real.toNNReal u2 := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal u1 hu10, Real.coe_toNNReal u2 hu20]
    exact hu12
  have hc2t : (Real.toNNReal u2 : Time) ≤ t := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal u2 hu20]
    exact hu2t
  intro x y hyJ
  apply passage_eq_of_ring_free he hc12 hc2t
  intro v hv1 hv2 a₀ ha₀ hring
  have hv_le_t : v ≤ t := le_trans hv2 hc2t
  have ha_mem : a₀ ∈ coneAnchors n t J := by
    apply coneAnchors_mem hyJ
    exact ha₀
  have hvr : (v : ℝ) ∈ ringTimesSet n t J := by
    refine ⟨v, ⟨hv_le_t, a₀, ha_mem, hring⟩, rfl⟩
  have hlt1 : u1 < (v : ℝ) := by
    have h1 : ((Real.toNNReal u1 : Time) : ℝ) < (v : ℝ) := by exact_mod_cast hv1
    rwa [Real.coe_toNNReal u1 hu10] at h1
  have hle2 : (v : ℝ) ≤ u2 := by
    have h1 : (v : ℝ) ≤ ((Real.toNNReal u2 : Time) : ℝ) := by exact_mod_cast hv2
    rwa [Real.coe_toNNReal u2 hu20] at h1
  exact hno (v : ℝ) hvr ⟨hlt1, hle2⟩

lemma lScoreR_eq_of_no_ring {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω)) (hreg : regular (N ω))
    {t : Time} {J : Finset ℤ} {u1 u2 : ℝ}
    (hu10 : 0 ≤ u1) (hu12 : u1 ≤ u2) (hu2t : u2 ≤ (t : ℝ))
    (hno : ∀ r ∈ ringTimesSet (N ω) t J, ¬ (u1 < r ∧ r ≤ u2))
    (y : ℤ) (hyJ : y ∈ J) :
    lScoreR P N B read u ν θ y (wCT (Real.toNNReal u1) t) ω =
      lScoreR P N B read u ν θ y (wCT (Real.toNNReal u2) t) ω := by
  have hpass := passage_eq_all_of_no_ring (n := N ω) (b := marks (B ω)) he hreg hu10 hu12 hu2t hno
  have hc1t : (Real.toNNReal u1 : Time) ≤ t := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal u1 hu10]
    exact le_trans hu12 hu2t
  have hc2t : (Real.toNNReal u2 : Time) ≤ t := by
    apply (NNReal.coe_le_coe).mp
    rw [Real.coe_toNNReal u2 (le_trans hu10 hu12)]
    exact hu2t
  have hw1 : wCT (Real.toNNReal u1) t = (⟨(Real.toNNReal u1, t), hc1t⟩ : Window) := by
    apply Subtype.ext
    apply Prod.ext
    · exact min_eq_left hc1t
    · rfl
  have hw2 : wCT (Real.toNNReal u2) t = (⟨(Real.toNNReal u2, t), hc2t⟩ : Window) := by
    apply Subtype.ext
    apply Prod.ext
    · exact min_eq_left hc2t
    · rfl
  rw [hw1, hw2]
  have hchoice : choices (N ω) (marks (B ω)) y
      (⟨(Real.toNNReal u1, t), hc1t⟩ : Window) .output =
      choices (N ω) (marks (B ω)) y (⟨(Real.toNNReal u2, t), hc2t⟩ : Window) .output := by
    ext ⟨i, q⟩
    simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish]
    rw [hpass (y + i) y hyJ]
  have hline : lineScore (N ω) (marks (B ω)) y
      (⟨(Real.toNNReal u1, t), hc1t⟩ : Window) .output (u + θ) =
      lineScore (N ω) (marks (B ω)) y (⟨(Real.toNNReal u2, t), hc2t⟩ : Window) .output (u + θ) := by
    unfold lineScore
    rw [hchoice]
  rw [lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he,
    lScoreR_eq_lineScore hread_eq u ν θ y _ ω hgood he]
  exact hline

end Scores
end AffineTails
end TetrominoDeposition.Speed
