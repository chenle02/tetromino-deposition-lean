/-
Le Chen. Proof of A1c `NearbySlopes`, the "Nearby slopes" step of L:power-affine-paths. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Speed.NearbySize
public import TetrominoDeposition.Speed.NearbyCount
public import TetrominoDeposition.Cell.ScoreConvex
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Speed

open Graphical Cell

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

lemma int_sub_const {f : S → ℝ} (hf : Integrable f P) (k : ℝ) :
    ∫ ω, (f ω - k) ∂P = ∫ ω, f ω ∂P - k := by
  rw [integral_sub hf (integrable_const k)]
  simp

lemma setInt_sub_const {f : S → ℝ} (hf : Integrable f P) (A : Set S) (k : ℝ) :
    ∫ ω in A, (f ω - k) ∂P = (∫ ω in A, f ω ∂P) - P.real A * k := by
  rw [integral_sub hf.integrableOn (integrable_const k), setIntegral_const, smul_eq_mul]

/-- A1c clause A, with C = 18. -/
theorem nearbySlopes.{w} : NearbySlopes.{w} := by
  refine ⟨18, by norm_num, ?_⟩
  intro α hα S _ P _ N B hM u ν h0 hh haff T hT s hs θ hθ y
  set vel := velocity P N (marks ∘ B) u with hvel
  set Xs := scoreFromZero N (marks ∘ B) .output (u + θ) y s
  set Ys := scoreFromZero N (marks ∘ B) .output (u - θ) y s
  set Zs := scoreFromZero N (marks ∘ B) .output u y s
  set kX := (s : ℝ) * (vel + ν * θ)
  set kY := (s : ℝ) * (vel + ν * (-θ))
  set D := horizonScale (affineMean P N B u) T
  -- integrability and association (A1b) at the level c + kX
  set c := ∫ ω, (Xs ω - kX) ∂P
  have hA := scoreAssociation α hα S P N B hM u θ y s (c + kX)
  dsimp only at hA
  obtain ⟨hXi, hYi, hass⟩ := hA
  have hZi : Integrable Zs P := Competition.score_int hM s y u
  have hXi' : Integrable (fun ω => Xs ω - kX) P := hXi.sub (integrable_const kX)
  have hYi' : Integrable (fun ω => Ys ω - kY) P := hYi.sub (integrable_const kY)
  have hZi' : Integrable (fun ω => Zs ω - (s : ℝ) * vel) P := hZi.sub (integrable_const _)
  refine ⟨hXi', ?_⟩
  -- means at most zero (deficit and the affine hypothesis)
  obtain ⟨Cd, -, hd⟩ := scoreDeficit α hα (|u| + h0) (by positivity)
  have huX : |u + θ| ≤ |u| + h0 := (abs_add_le u θ).trans (by linarith)
  have huY : |u - θ| ≤ |u| + h0 := by
    rw [sub_eq_add_neg]
    exact (abs_add_le u (-θ)).trans (by rw [abs_neg]; linarith)
  have hdX := hd S P N B hM (u + θ) huX y s
  have hdY := hd S P N B hM (u - θ) huY y s
  dsimp only at hdX hdY
  obtain ⟨-, hX0, -⟩ := hdX
  obtain ⟨-, hY0, -⟩ := hdY
  have hvX : velocity P N (marks ∘ B) (u + θ) = vel + ν * θ := haff θ hθ
  have hvY : velocity P N (marks ∘ B) (u - θ) = vel + ν * (-θ) := by
    rw [sub_eq_add_neg]; exact haff (-θ) (by rwa [abs_neg])
  rw [hvX] at hX0
  rw [hvY] at hY0
  have hXm : c ≤ 0 := by
    simp only [c]; rw [int_sub_const hXi]; linarith
  have hYm : ∫ ω, (Ys ω - kY) ∂P ≤ 0 := by
    rw [int_sub_const hYi]; linarith
  -- X + Y ≥ 2 Z (convexity of the score in the slope)
  have hsum : ∀ᵐ ω ∂P, 2 * (Zs ω - (s : ℝ) * vel) ≤ (Xs ω - kX) + (Ys ω - kY) := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hw
    have hcv := (lineScore_convex hw.1 hw.2 ((marks ∘ B) ω) y (initialWindow s) .output).2
      (mem_univ (u + θ)) (mem_univ (u - θ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcv
    rw [show (1 / 2 : ℝ) * (u + θ) + 1 / 2 * (u - θ) = u by ring] at hcv
    have hk : kX + kY = 2 * ((s : ℝ) * vel) := by simp only [kX, kY]; ring
    have e1 : Zs ω = lineScore (N ω) ((marks ∘ B) ω) y (initialWindow s) .output u := rfl
    have e2 : Xs ω = lineScore (N ω) ((marks ∘ B) ω) y (initialWindow s) .output (u + θ) := rfl
    have e3 : Ys ω = lineScore (N ω) ((marks ∘ B) ω) y (initialWindow s) .output (u - θ) := rfl
    rw [e1, e2, e3]
    linarith
  -- E|Z| ≤ D (site translation and the sizes)
  have hZD : ∫ ω, |Zs ω - (s : ℝ) * vel| ∂P ≤ D := by
    have e := ((same_score (cell_inputs hM) .output u s y).comp
      (show Measurable fun x : ℝ => |x - (s : ℝ) * vel| by fun_prop)).integral_eq
    simp only [Function.comp_apply] at e
    have em : affineMean P N B u s =
        ∫ ω, |scoreFromZero N (marks ∘ B) .output u 0 s ω - (s : ℝ) * vel| ∂P := by
      simp [affineMean, affineScore, hvel]
    have hsz := (affine_size hM hα u hT).2 s hs
    rw [em, ← e] at hsz
    linarith
  -- association of the centred scores at the level c
  have hset : {ω | c < Xs ω - kX} = {ω | c + kX < Xs ω} := by
    ext ω
    show c < Xs ω - kX ↔ c + kX < Xs ω
    constructor <;> intro hh <;> linarith
  have hass' : P.real {ω | c < Xs ω - kX} * ∫ ω, (Ys ω - kY) ∂P ≤
      ∫ ω in {ω | c < Xs ω - kX}, (Ys ω - kY) ∂P := by
    rw [hset, int_sub_const hYi, setInt_sub_const hYi]
    nlinarith [hass]
  exact count_eighteen hXi' hYi' hZi' rfl hXm hYm hsum hZD hass'

end TetrominoDeposition.Speed
