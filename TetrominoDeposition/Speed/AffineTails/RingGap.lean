/-
Le Chen. Unit (iii) AffineTails: positive pairwise separation of finite sets of
real ring times (so intervals shorter than that gap contain at most one ring
time) and the `maxScore` bounds at exact and grid cuts from `endNonStop` and
`fstopB` non-stop tests via the one-ring jump bound.
-/
module

public import TetrominoDeposition.Speed.AffineTails.OneRingJump
public import TetrominoDeposition.Speed.AffineTails.TailChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}

lemma exists_finset_pos_separation (F : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r₁ ∈ F, ∀ r₂ ∈ F, r₁ ≠ r₂ → δ ≤ |r₁ - r₂| := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F ha ih =>
      obtain ⟨δ₀, hδ₀, hsep⟩ := ih
      by_cases hFne : F.Nonempty
      · have hDne : (F.image (fun r => |a - r|)).Nonempty := hFne.image _
        have hmin_mem := Finset.min'_mem _ hDne
        rw [Finset.mem_image] at hmin_mem
        obtain ⟨r₀, hr₀F, hr₀eq⟩ := hmin_mem
        have hda_pos : (0 : ℝ) < (F.image (fun r => |a - r|)).min' hDne := by
          rw [← hr₀eq, abs_pos, sub_ne_zero]
          intro har
          subst har
          exact ha hr₀F
        have hδpos : (0 : ℝ) < min δ₀ ((F.image (fun r => |a - r|)).min' hDne) := lt_min hδ₀ hda_pos
        refine ⟨min δ₀ ((F.image (fun r => |a - r|)).min' hDne), hδpos, ?_⟩
        intro r₁ hr₁ r₂ hr₂ hne12
        rw [Finset.mem_insert] at hr₁ hr₂
        rcases hr₁ with h1 | h1 <;> rcases hr₂ with h2 | h2
        · exact (hne12 (h1.trans h2.symm)).elim
        · subst r₁
          have hle_da : (F.image (fun r => |a - r|)).min' hDne ≤ |a - r₂| :=
            Finset.min'_le _ _ (by rw [Finset.mem_image]; exact ⟨r₂, h2, rfl⟩)
          exact le_trans (min_le_right _ _) hle_da
        · subst r₂
          have hle_da : (F.image (fun r => |a - r|)).min' hDne ≤ |a - r₁| :=
            Finset.min'_le _ _ (by rw [Finset.mem_image]; exact ⟨r₁, h1, rfl⟩)
          have hcomm : |r₁ - a| = |a - r₁| := abs_sub_comm _ _
          rw [hcomm]
          exact le_trans (min_le_right _ _) hle_da
        · have hs := hsep r₁ h1 r₂ h2 hne12
          exact le_trans (min_le_left _ _) hs
      · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
        refine ⟨δ₀, hδ₀, ?_⟩
        intro r₁ hr₁ r₂ hr₂ hne12
        simp [hFempty] at hr₁ hr₂
        exact (hne12 (hr₁.trans hr₂.symm)).elim

lemma ringTimesOn_honly_of_len_lt {n : Counts} (hreg : regular n) (S_hor : Time) (A : Finset ℤ)
    {δ : ℝ} (hδ : ∀ r₁ ∈ (ringTimesOn_finite hreg S_hor A).toFinset,
      ∀ r₂ ∈ (ringTimesOn_finite hreg S_hor A).toFinset, r₁ ≠ r₂ → δ ≤ |r₁ - r₂|)
    {x1 x2 : ℝ} (hlen : x2 - x1 < δ) :
    ∀ r₁ ∈ ringTimesOn n S_hor A, ∀ r₂ ∈ ringTimesOn n S_hor A,
      r₁ ∈ Ioc x1 x2 → r₂ ∈ Ioc x1 x2 → r₁ = r₂ := by
  intro r₁ hr₁ r₂ hr₂ h1 h2
  have hr1F := (Set.Finite.mem_toFinset (ringTimesOn_finite hreg S_hor A)).mpr hr₁
  have hr2F := (Set.Finite.mem_toFinset (ringTimesOn_finite hreg S_hor A)).mpr hr₂
  by_contra hne
  have hsep := hδ r₁ hr1F r₂ hr2F hne
  have habs : |r₁ - r₂| ≤ x2 - x1 := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

lemma maxScore_le_of_endNonStop_at {u ν h R : ℝ} {L : ℕ} {Cand : Time → Finset Time}
    {t : Time} {i : ℤ} {q : Time} {ω : S}
    (hE : ω ∈ endNonStop P N B read u ν h R L Cand t i) (hq : q ∈ Cand t) :
    maxScore P N B read u ν (boxI L i) (slopes2 h) t (q : ℝ) ω ≤ R := by
  have hnot := (mem_endNonStop (P := P) (read := read)).mp hE q hq
  exact not_lt.mp hnot

lemma maxScore_le_of_fstopB_above_at {u ν h R : ℝ} {L : ℕ} {Cand : Time → Finset Time}
    {t : Time} {i : ℤ} {c q' : Time} {ω : S}
    (hAc : ω ∈ fstopB P N B read u ν h R L Cand t i c) (hq' : q' ∈ Cand t) (hcc' : c < q') :
    maxScore P N B read u ν (boxI L i) (slopes2 h) t (q' : ℝ) ω ≤ R := by
  have h2 := (mem_fstopB (P := P) (read := read)).mp hAc |>.2 q' hq' hcc'
  exact not_lt.mp h2

lemma maxScore_le_of_near_nonstop (N : S → Counts) (B : S → Bits) (read : Counts × Marks → ScoreField)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν h : ℝ) (_hh : 0 < h) (L : ℕ) (i : ℤ) (J₀ G δ : ℝ)
    (hJ₀b : ∀ θ ∈ slopes2 h, 4 + 4 * |u + θ| ≤ J₀) (hG : ∀ θ ∈ slopes2 h, |velocity P N (marks ∘ B) u + ν * θ| ≤ G)
    (t S_hor : Time) (htS : t ≤ S_hor) (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hL : 1 ≤ L) {x1 x2 R : ℝ} (hx10 : 0 ≤ x1) (hx12 : x1 ≤ x2) (hx2t : x2 ≤ (t : ℝ))
    (hnon : maxScore P N B read u ν (boxI L i) (slopes2 h) t x2 ω ≤ R)
    (hdist : x2 - x1 ≤ δ)
    (honly : ∀ r₁ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t (boxI L i)),
      ∀ r₂ ∈ ringTimesOn (N ω) S_hor (wideAnchors (N ω) t (boxI L i)),
        r₁ ∈ Ioc x1 x2 → r₂ ∈ Ioc x1 x2 → r₁ = r₂) :
    maxScore P N B read u ν (boxI L i) (slopes2 h) t x1 ω ≤ R + (J₀ + δ * G) := by
  have hJne : (boxI L i).Nonempty := boxI_nonempty hL i
  have hΘne : (slopes2 h).Nonempty := slopes2_nonempty h
  have hG0 : (0 : ℝ) ≤ G := le_trans (abs_nonneg _) (hG h (by rw [mem_slopes2]; exact Or.inr rfl))
  have hJ₀0 : (0 : ℝ) ≤ J₀ := by
    have h1 := hJ₀b h (by rw [mem_slopes2]; exact Or.inr rfl)
    have h2 : (0 : ℝ) ≤ 4 + 4 * |u + h| := by positivity
    linarith
  have hjump := maxScore_jump_left_le (P := P) (N := N) (B := B) (read := read) hread_eq u ν hJne hΘne
    (J := boxI L i) (Θ := slopes2 h) (t := t) (S_hor := S_hor) htS (J₀ := J₀) (G := G) hJ₀0 hJ₀b hG0 hG
    ω hgood he hx10 hx12 hx2t honly
  have hx21 : (0 : ℝ) ≤ x2 - x1 := by linarith
  have hmul : (x2 - x1) * G ≤ δ * G := mul_le_mul_of_nonneg_right hdist hG0
  linarith

end AffineTails
end TetrominoDeposition.Speed
