/-
Le Chen. P:sh-chord B2. Pay for all used levels and the terminal connection at the same scale.
Adapted from Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Fixed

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
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

/-- E:sh-chord-12. The parameters of the plan are fixed before the
duration, horizon and prescribed integer start. -/
theorem join_at (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hd : 0 < d) (hd' : d < 1)
    (ht : TwoChoices μ P N B v d) : Join μ P N B v d := by
  obtain ⟨ρ,hρ,hc,g,hg,htape⟩ := build_model h
  obtain ⟨C,l₀,hC,hl,hf⟩ := family hμ h hc hg htape ht
  intro η hη
  obtain ⟨H,u,hH,hu,hconn⟩ := connect hμ hc hd hd' hη
  obtain ⟨A,hA,ha⟩ := Edge.poly_le_exp
  obtain ⟨S,hS,hs⟩ := Edge.geom_sq_bound
  let J := ⌈max u (4*(8+2*C)/((d/32)^2*η))⌉₊
  have hJ : u ≤ J := (le_max_left _ _).trans (Nat.le_ceil _)
  have hj := hu.trans hJ
  have hsize : 4*(8+2*C)/((d/32)^2*η) ≤ J := (le_max_right _ _).trans (Nat.le_ceil _)
  let A₀ := 2*J*l₀*A*|v+H|
  have h₀ : 0 ≤ A₀ := by unfold A₀; positivity
  refine ⟨mass C S η J + A₀,add_pos_of_pos_of_nonneg (mass_pos hC hS hη _) h₀,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (12*J*l₀)] with r hr hrl
  intro T hT x hx
  let t := r.toNNReal
  have he : (t:ℝ) = r := Real.coe_toNNReal _ (zero_le_one.trans hr)
  obtain ⟨F,hf',hstats⟩ := hf T
  obtain ⟨I,hi,hu',hcost⟩ := stop (t:=t) hu hJ hl (by rw [he]; exact hrl)
    (show 1 ≤ K μ P N B v T from le_max_left _ _) v H hA ha
  have hpos : ∀ i < I, (0:ℝ) < lev t J i :=
    fun i hi' => zero_lt_one.trans_le (hl.trans (hi i hi').1)
  have hT' : (t:ℝ) ≤ T := he ▸ hT
  have hw := fixed (v:=v) (T:=T) (H:=H) (A:=A₀) hμ hc hg htape hd hC hη
    (show 1 ≤ (t:ℝ) by rwa [he]) hj hsize hf' hpos
    (fun i hi' => hstats _ (hi i hi').1 ((hi i hi').2.trans hT'))
    hs (hconn _ hu') hcost x (by rwa [he])
  rw [he] at hw
  exact hw

end TetrominoDeposition.Sh.ChordEdge.Joining
