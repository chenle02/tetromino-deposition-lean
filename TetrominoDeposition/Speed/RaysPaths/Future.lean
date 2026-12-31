/-
Le Chen. A fresh continuation after the first high prefix. Book, Chapter 14. Physical units.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Stopping
public import TetrominoDeposition.Speed.AffineTails.LTMarkov

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

universe v
variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

def bad (u ν h D W A : ℝ) (a t : Time) (m : ℕ) (b i : ℤ) (L : ℕ) :=
  missed X.N X.B a m b L ∪
  innerBad X.N X.B u ν h (velocity X.law X.N (marks ∘ X.B) u) W i A (a+m) (t+m) ∪
  {ω | winAffineScore X.law X.N X.B u ν 0 i (wCT (a+m) (t+m)) ω < -(A*D)}

lemma bad_reads (u ν h D W A : ℝ) {a t : Time} (hat : a ≤ t) (m : ℕ) (b i : ℤ) (L : ℕ) :
    X.Reads (X.future ((X.α:ℝ)*a)) (bad X u ν h D W A a t m b i L) := by
  have ha : (a:ℝ) ≤ ((a+(m:Time):Time):ℝ) := by simp
  have ht' : a + (m:Time) ≤ t + m := add_le_add_left hat _
  refine ((missed_reads X a m b L).union ?_).union ?_
  · exact innerBad_reads_future (hα := X.pos) X.clocks u ν h _ W i A ht' a.coe_nonneg ha
  · exact wCT_lt_reads_future (hα := X.pos) (read := fun p => scores p.1 p.2)
      (fun _ _ _ _ => rfl) X.clocks u ν (-(A*D)) i ht' a.coe_nonneg ha

lemma bad_prob {u ν h D W A c : ℝ} {a t : Time} {m : ℕ} {b i : ℤ} {L : ℕ}
    (hat : a ≤ t) (ht : 1 ≤ (t:ℝ)) (hD : 0 < D)
    (he : horizonScale (affineMean X.law X.N X.B u) t ≤ D)
    (hc : NearbySpec.{v} c) (hc' : 0 < c) (hA : 8*c ≤ A) (hh : 0 < h)
    (hv : ∀ θ : ℝ, |θ| ≤ h → velocity X.law X.N (marks ∘ X.B) (u+θ) =
      velocity X.law X.N (marks ∘ X.B) u + ν * θ)
    (hm : X.law.real (missed X.N X.B a m b L) ≤ 1/8)
    (hi : X.law.real (firstEvent X.N X.B u ν h (velocity X.law X.N (marks ∘ X.B) u)
      W i A (t+m)) ≤ 1/8) :
    X.law.real (bad X u ν h D W A a t m b i L) ≤ 1/2 := by
  have ht' : a + (m:Time) ≤ t + m := add_le_add_left hat _
  have hpos : 0 < A * D := mul_pos (by linarith) hD
  have hb := wScoreR_lt_markov (read := fun p => scores p.1 p.2) X.pos
    (fun _ _ _ _ => rfl) X.clocks hc u ν h hh hv ht ht'
    (by rw [NNReal.coe_sub ht', NNReal.coe_add, NNReal.coe_add]; linarith [a.coe_nonneg]) i hpos
  have hlow : c * horizonScale (affineMean X.law X.N X.B u) t / (A*D) ≤ 1/8 := by
    rw [div_le_iff₀ hpos]
    linarith [mul_le_mul_of_nonneg_left he hc'.le,mul_le_mul_of_nonneg_right hA hD.le]
  unfold bad
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add hm ((measureReal_mono (innerBad_subset_firstEvent ht')).trans hi)))
    (hb.trans hlow)).trans ?_
  norm_num

end TetrominoDeposition.Speed.RaysPaths
