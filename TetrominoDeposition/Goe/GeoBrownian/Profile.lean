/- Le Chen. Stationary rows in passage labels. A label i corresponds to site -i. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Reverse
public import TetrominoDeposition.Goe.GeoWalk.Increment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo.Tilt

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights} {n L : ℕ}

def profile (n : ℕ) (s : Sample) (i : ℤ) := H n s (-i)

lemma profile_meas (n : ℕ) : Measurable (profile n) := by
  exact Measurable.of_eval fun i => (measurable_pi_apply (-i)).comp (H_meas n)

lemma flipped (p : ℝ) (n : ℕ) : EdgeRatios (b p n) (a p n) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := edges p n
  exact ⟨h₃,h₄,h₁,h₂, (mul_comm _ _).trans h₅⟩

lemma start (hw : FairWeights μ w) (p : ℝ) (n : ℕ) :
    GeoStart (μ.prod (law p)) (b p n) (a p n) (fun q => profile n q.2)
      (fun q => layersOf (w q.1)) := by
  have h := edges p n
  have := geoLaw_prob h.1.le h.2.1
  have := geoLaw_prob h.2.2.1.le h.2.2.2.1
  have step (s : Sample) (i : ℤ) : ExpLayer.diff (profile n s) i = -s (n,-i-1) := by
    rw [← H_diff n s (-i-1)]
    simp only [ExpLayer.diff, profile, show -(i+1) = -i-1 by ring, sub_add_cancel, neg_sub]
  refine geoStart_of_fair (flipped p n) hw (fun s => by simp [profile,H]) ?_ ?_
  · intro i
    simp only [step]
    have hi := H_law p n (-i-1)
    simp only [H_diff] at hi
    have hm : Measurable (fun s : Sample => s (n,-i-1)) := measurable_pi_apply _
    refine ⟨hm.neg.aemeasurable, ?_⟩
    rw [show (fun s : Sample => -s (n,-i-1)) = Neg.neg ∘ (fun s => s (n,-i-1)) from rfl,
      ← Measure.map_map measurable_neg hm, hi.map_eq]
    unfold geoStep
    rw [Measure.map_map measurable_neg (by fun_prop), ← Measure.prod_swap (μ := geoLaw (a p n))
      (ν := geoLaw (b p n)), Measure.map_map (by fun_prop) measurable_swap]
    simp [Function.comp_def]
  · have hi := H_indep p n
    simp only [H_diff] at hi
    simp only [step]
    exact (hi.precomp (g := fun i : ℤ => -i-1) (by intro i j e; simpa using e)).comp
      (fun _ x => -x) (fun _ => measurable_neg)

def output (n L : ℕ) (w : Weights) (s : Sample) (j : ℤ) :=
  (Reverse.height (profile n s) w L (-j) - 2*L - j) / height n

lemma maximum (hmax : RowMaximum) (hn : 0 < n) (w : Weights) (s : Sample) (L : ℕ) (j : ℤ) :
    IsGreatest ((fun i => scaledH n s i + scaled n w L i j) '' Icc (j - L) j)
      (output n L w s j) := by
  obtain ⟨⟨i,hi,e⟩,hu⟩ := hmax (profile n s) w L j
  have eq (k : ℤ) : scaledH n s k + scaled n w L k j =
      (profile n s (-k) + passage w k 0 L j - 2*L - j) / height n := by
    simp only [scaledH,scaled,centred,profile,neg_neg,height]
    ring
  refine ⟨⟨i,hi,?_⟩, ?_⟩
  · dsimp only at e ⊢; rw [eq,e]; rfl
  · rintro _ ⟨k,hk,rfl⟩
    dsimp only; rw [eq]
    have ht : profile n s (-k) + passage w k 0 L j ≤ rows (profile n s) (layersOf w) L (-j) :=
      hu ⟨k,hk,rfl⟩
    unfold output Reverse.height
    exact div_le_div_of_nonneg_right (by linarith) (height_pos hn).le

end TetrominoDeposition.Goe.Geo.Tilt
