module

public import TetrominoDeposition.Cell.DirectionPeak
public import TetrominoDeposition.Cell.DirectionBudget
public import TetrominoDeposition.Cell.DirectionMoments
public import TetrominoDeposition.Cell.DirectionConvex
public import TetrominoDeposition.Cell.SpeedConvex

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time}
  {C c A η : ℝ} {B : ℝ → ℝ} {v : ℝ → ℝ} {t₀ : ℝ}

def high (N : Ω → Counts) (M : Ω → Bits) (t : Time) (v h K : ℝ) :=
  {ω | K < scoreFromZero N (marks ∘ M) .output h 0 t ω +
    scoreFromZero N (marks ∘ M) .output (-h) 0 t ω - 2*(t:ℝ)*v}

def TestAt (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (v : ℝ → ℝ) (t : Time) (η A h K : ℝ) :=
  directionTests P N M (v 0) t η h K → (t:ℝ) * kappa v (h/4) ≤ A*K

lemma fail_third (p : Budget C c A η)
    (hp : MarkedClocks α P N M) (hv : velocity P N (marks ∘ M) = v)
    (ht : 0 < (t:ℝ)) (ht' : t₀ ≤ (t:ℝ)) (hb : 0 < B t)
    (hinv : (t:ℝ) * kappa v (1 / B t) = B t)
    (hpen : IntervalPenalty P N M (v 0) B t₀ C c)
    (hf : ∀ s : Time, s ≤ t → ∀ z : ℝ, 1 ≤ z →
        P.real {ω | z * B t < |scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ)*v 0|}
          ≤ C * Real.exp (-(c*z)))
    (htest : TestAt P N M v t η A (p.J/B t) (4*p.D*B t)) :
    η < P.real (high N M t (v 0) (p.J/B t) (4*p.D*B t)) := by
  have hj := p.jp
  have hd := p.dp
  have hconv : ConvexOn ℝ univ v := hv ▸ speed_convex (cell_inputs hp) .output
  have hε : 2*A*(2*p.D/p.J) < 1/4 := by
    rw [← mul_div_assoc,div_lt_iff₀ hj]
    linarith [p.gap]
  have hg := test_gap hconv ht hb p.J4 hε hinv
  rw [show 2*(2*p.D/p.J)*p.J*B t = 4*p.D*B t by field_simp; ring] at hg
  by_contra! hlow
  apply hg.not_ge
  apply htest
  let r := 4*p.D*B t / (p.J/B t)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ B t ^ 2 := by
    unfold r
    rw [div_le_iff₀ (by positivity : 0 < p.J/B t),← mul_div_assoc,le_div_iff₀ hb]
    convert mul_le_mul_of_nonneg_right p.radius (sq_nonneg (B t)) using 1 <;> ring
  have hn (ω : Ω) : 0 ≤ peak N M (v 0) t r ω := by
    obtain ⟨i,_,he⟩ := peak_mem N M (v 0) t hr ω
    rw [← he]
    exact le_max_right _ _
  have h2 := moment_bounds p.Cp p.cp hb (peak_ae hp (v 0) t r) hn
    (fun _ hu => peak_tail hp hpen ht' hb hr hr' hu) p.first p.second
  refine ⟨?_,h2.2.1,h2.2.2,hlow⟩
  intro s hs
  exact (moment_bounds p.Cp p.cp hb
    (((score_int hp 0 s 0).aemeasurable.sub_const ((s:ℝ)*v 0)).norm)
    (fun _ => norm_nonneg _) (hf s hs) p.first p.second).1

end TetrominoDeposition.Cell.Direction
