/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.TiltMix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s x y w p z h e d b r t X Y Z m θ L R : ℝ}

lemma level_distance (hv : ConvexOn ℝ univ v) (ha : 0 < a) (hs : 0 < s)
    (hh : 0 < h) (hx : x ∈ Icc (-a) a) (hy : y ∈ nearSlopes v a s X h) :
    let J := nearSlopes v a s X h
    |x-y| * h ≤ (sSup J-sInf J)*(h+tiltLoss v a s X x) := by
  obtain ⟨p,hp,he,_⟩ := best_point hv ha s X
  have hE := loss_nonneg hv ha s X hx
  let E := tiltLoss v a s X x
  let t := h/(h+E)
  have ht : 0 ≤ t := div_nonneg hh.le (add_nonneg hh.le hE)
  have ht' : t ≤ 1 := (div_le_one (by unfold E; positivity)).mpr (le_add_of_nonneg_right hE)
  have hb : t*E ≤ h := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by unfold E; positivity)]
    nlinarith
  have hc : p ∈ nearSlopes v a s X h := ⟨hp,by linarith⟩
  have hq := (near_convex hv hs X a h) hc hy (sub_nonneg.mpr ht') ht (by ring)
  simp only [smul_eq_mul] at hq
  exact scaled_distance hE hh (near_distance hv ha hh
    (move_to_minimum hv hs hp he hx ht ht' hb) hq)

lemma level_length (hv : ConvexOn ℝ univ v) (ha : 0 < a) (hs : 0 < s)
    (hh : 0 < h) (X : ℝ) :
    let J := nearSlopes v a s X h
    0 < sSup J-sInf J := by
  intro J
  obtain ⟨hl,hr⟩ := near_extrema hv ha hh s X
  by_contra! he
  have hz : sSup J-sInf J = 0 := le_antisymm he (sub_nonneg.mpr (hr.2 hl.1))
  have hu (x : ℝ) (hx : x ∈ Icc (-a) a) : x = sInf J := by
    have hd : |x-sInf J| * h ≤ (sSup J-sInf J)*(h+tiltLoss v a s X x) :=
      level_distance hv ha hs hh hx hl.1
    rw [hz,zero_mul] at hd
    by_contra hne
    exact hd.not_gt (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hh)
  linarith [hu (-a) ⟨le_rfl,by linarith⟩,hu a ⟨by linarith,le_rfl⟩]

end Chord

end TetrominoDeposition.Cell
