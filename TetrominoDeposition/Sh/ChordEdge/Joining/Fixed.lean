/-
Le Chen. P:sh-chord B2. A fixed plan and a prescribed starting site. Adapted from
Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Finish
public import TetrominoDeposition.Sh.ChordEdge.Joining.Connection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
open Edge (lev lev_coe nnJ nnJ_ge nn_lev)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

/-- Combine the fresh level estimates, the terminal interval and the total
shortfall on one record. The exceptional set may depend on x. -/
theorem fixed (hμ : 0 < chordClock μ) (hc : Inputs μ ρ frames labels)
    (hg : MeasurePreserving g P ρ) (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω))
    (hd : 0 < d) (hC : 0 < C) (hη : 0 < η) (hr : 1 ≤ (t:ℝ))
    (hJ : (1:ℝ) ≤ J) (hsize : 4*(8+2*C)/((d/32)^2*η) ≤ J)
    {F : Time → Kit} (hf : ∀ l : Time, Rules μ l (F l))
    (hl : ∀ i < I, (0:ℝ) < lev t J i)
    (hs : ∀ i < I, ∀ b, Stats ρ (F (lev t J i)) b (chordClock μ*v)
      (scale μ P N B v T (lev t J i)) (lev t J i) C (turn d (lev t J i) b))
    {S A : ℝ} (hS : ∀ k : ℕ, ∑ i ∈ range k, ((i:ℝ)+1)^2 * ((1/2:ℝ)^(1/16:ℝ))^i ≤ S)
    (hconn : ∀ y : ℤ, |(y:ℝ) - centre t d I| ≤ d/16*left t I →
      let τ := chordTime μ (left t I)
      ρ {f | ¬ probe (initialWindow τ) y 0 (-⌊H*left t I⌋) (tape (early τ f))} ≤
        ENNReal.ofReal (η/4))
    (hstop : left t I * (v+H) ≤ A * scale μ P N B v T t)
    (x : ℤ) (hx : |(x:ℝ) - (1-d/2)*t| ≤ d/16*t/12) :
    AtLeast P (1-η) fun ω => ∃ q : ℤ,
      passage (N ω) (B ω) 0 (chordTime μ t) x 0 = ↑q ∧
      (t:ℝ)*v - (mass C S η J + A)*scale μ P N B v T t ≤ q := by
  have hj : 0 < J := by exact_mod_cast (zero_lt_one.trans_le hJ)
  let pl := plan ρ F t J x (chordClock μ*v) d
  let M := scale μ P N B v T t
  let B₀ := mass C S η J
  let U := ENNReal.ofReal (B₀*M)
  let cost := fun i => ENNReal.ofReal (C * scale μ P N B v T (lev t J i))
  let risk := fun i => ENNReal.ofReal ((8+2*C) / ((d/32)^2*nnJ J i))
  let τ := chordTime μ (left t I)
  have hM : 0 < M := zero_lt_one.trans_le (Boxes.scale_one hr)
  have hB : 0 < B₀ := mass_pos hC (by simpa using hS 0) hη J
  have hU : U ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hB hM)).ne'
  have hx' : |(pl.x:ℝ) - centre t d 0| ≤ threshold t d J 0 := by
    rw [start_test t d hj,centre,left_zero]
    exact hx
  obtain ⟨Bad,hBad,hpath⟩ := film_join (c:=cost) (Cs:=U) (εF:=ENNReal.ofReal (η/4)) hc pl
    (fun i => (hf (lev t J i)).ch) (fun i => (hf (lev t J i)).wt) I
    (fun i hi b => (hs i hi b).valid) (fun i hi b => (hs i hi b).short)
    (centre t d) (threshold t d J) risk
    (fun i hi y hy => level hc hf hj hC hd (hl i hi) (hs i hi) x y hy)
    hx' τ (-⌊H*left t I⌋) (fun y hy => hconn y (hy.trans (last_test t hd hj I)))
    hU ENNReal.ofReal_ne_top
  have hb : ρ Bad ≤ ENNReal.ofReal η := by
    have h1 : ∑ i ∈ range I, risk i ≤ ENNReal.ofReal (η/2) :=
      misses (by positivity) hd hη hj hsize I
    have h2 : (∑ i ∈ range I, (pl.nn i:ℝ≥0∞)*cost i) / U ≤ ENNReal.ofReal (η/4) :=
      markov hC hη hJ hS hr v T I
    refine hBad.trans ((add_le_add (add_le_add h1 le_rfl) h2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  refine transport hc hg htape hη hb x _ _ ?_
  intro f hw hn
  obtain ⟨q,hq,hv⟩ := hpath f hw hn
  have ht : τ + pl.tot I = chordTime μ t := timing hμ hf hj I
  rw [ht] at hq
  have hu : U.toReal = B₀*M := ENNReal.toReal_ofReal (by positivity)
  rw [hu] at hv
  exact ⟨q,hq,settle (ρ:=ρ) (d:=d) (x:=x) hμ hf hj hstop hv⟩

end TetrominoDeposition.Sh.ChordEdge.Joining
