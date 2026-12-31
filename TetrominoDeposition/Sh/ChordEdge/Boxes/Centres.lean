/-
Le Chen. P:sh-chord B1. Tracking fast chains by a list of moving boxes. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Fast
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Rewards

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {γ ξ H : ℝ}

def leftEnd (r ρ : ℝ) (i : ℕ) (j : ℤ) := Edge.st 1 r (ρ*r/8) i j

lemma centres (hr : 1 ≤ r) (hρ : 0 < ρ) (hw : 4 ≤ ρ*r) (hγ : 0 < γ)
    (hL : 0 < L) (hl : 24 * (C+3) ≤ ρ * γ * L)
    {x : ℕ → ℤ} (hx : x k = 0)
    (hd : ∑ j ∈ Finset.range k, |disp r x j - 1| ≤ (C+3)*k/L) :
    ∃ s ∈ signedBall k ⌊γ*k⌋₊, ∀ i < k,
      x (k-i) ∈ Icc (leftEnd r ρ i (listOf s i))
        (leftEnd r ρ i (listOf s i) + (⌊ρ*r⌋₊:ℤ)) := by
  have hr0 := zero_lt_one.trans_le hr
  have ht : (r.toNNReal:ℝ) = r := Real.coe_toNNReal _ hr0.le
  have ht0 : 0 < (r.toNNReal:ℝ) := by rwa [ht]
  have hR : 3 * (1 * (r.toNNReal:ℝ)) * ∑ j ∈ Finset.range k, |Edge.zs 1 r.toNNReal x j| ≤
      ρ * r / 8 * (γ * k) := by
    have he : ∀ j, Edge.zs 1 r.toNNReal x j = disp r x j - 1 := by
      intro j
      rw [Edge.zs,ht,one_mul,sub_div,div_self hr0.ne']
      rfl
    have hu := Edge.centre_rate (a:=1) (C₀:=C) (k:=k) hρ hγ hL (by simpa using hl) ht0
    rw [ht] at hu
    simp only [he,ht]
    exact le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) hu
  have hn : 2*(ρ*r/8)+1 ≤ (⌊ρ*r⌋₊:ℝ) := by
    have h' := Edge.floor_room (t:=r.toNNReal) (ρ:=ρ) (by rwa [ht])
    rwa [ht] at h'
  obtain ⟨s,hs,hu⟩ := Edge.centre_list one_pos ht0 (by positivity) hx hR hn
  refine ⟨s,hs,fun i hi => ?_⟩
  simpa only [leftEnd,ht,Finset.mem_Icc,Set.mem_Icc] using hu i hi

/-- H is the upper cutoff. For a slow piece, charge at most 2H using the
absolute displacement error. For a fast piece, read its actual reward. -/
lemma piece_cost (hf : readyFilm f) (hr : 0 < r) (hM : 0 < M) (hσ : 0 < σ)
    (hH : 0 < H) {m : ℕ} (hy : y ∈ Icc z (z + (m:ℤ))) (s : Time)
    (hq : q ∈ weightsAt (frames f) (labels f) s (s+t) x y) :
    let A := read t m (-b) (offer v M r σ b) z (excerpt s t f)
    let d := ((x:ℝ) - y)/r
    let w := ((q:ℝ) - r*v)/M
    w ≤ Edge.clipB H A + max (w-H) 0 + (2*H/σ) * |d-1| := by
  intro A d w
  have hcap : w ≤ H + max (w-H) 0 := by linarith [le_max_left (w-H) 0]
  by_cases hd : 1 - σ ≤ d
  · have hu := best_weight hf.1 le_self_add hq
    obtain ⟨u,he,_⟩ := optimal_weight hf.1 le_self_add
      (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hu))
    rw [he,WithBot.coe_le_coe] at hu
    have ha : offer v M r σ b (x-y) u ≤ A :=
      (read_options hf s).2 (.inr ⟨y,hy,x,u,he,rfl⟩)
    rw [offer,Int.cast_sub,ite_eq_left ((le_div_iff₀ hr).mp hd)] at ha
    have hw : w ≤ A := le_trans (div_le_div_of_nonneg_right
      (sub_le_sub (Int.cast_le.mpr hu) le_rfl) hM.le) ha
    have hc : min A H ≤ Edge.clipB H A := le_max_right _ _
    have hx : w ≤ min A H + max (w-H) 0 := by
      rcases le_total A H with h|h
      · rw [min_eq_left h]
        linarith [le_max_right (w-H) 0]
      · rwa [min_eq_right h]
    exact hx.trans (le_trans (add_le_add hc le_rfl) (le_add_of_nonneg_right (by positivity)))
  · have hδ : σ ≤ |d-1| := by linarith [neg_le_abs (d-1)]
    have hu := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 2*H/σ by positivity)
    rw [div_mul_cancel₀ _ hσ.ne'] at hu
    linarith [(abs_le.mp (Edge.abs_clipB hH.le A)).1]

end TetrominoDeposition.Sh.ChordEdge.Boxes
