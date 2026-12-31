/-
Le Chen. A confined return and the flat height on any deterministic window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Deviations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Lift Confined Returns

/-- Choose the join constants and a summable tail before the marked space.
The upper height comparison uses the whole ring, while the lower bound
uses a return confined to the band of radius B(s)²/16. -/
theorem conditionalReturn.{u} : ConditionalReturn.{u} := by
  intro α ha
  obtain ⟨exist,join⟩ := conditionalJoin.{u} α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc C p q hC hp hq
  obtain ⟨K,d,hK,hd,hjoin⟩ := join B t₀ a R A c hr hA hc 1 C p le_rfl hC hp
  let r := q * Real.log 4 + 1
  have hrate : q * Real.log 4 < r := lt_add_one _
  obtain ⟨J,hJ⟩ := rates (r:=r) hK hd hr.2.2.1 hr.2.1 hc t₀
  obtain ⟨F,hF,hbound⟩ := dyadic_moment.{u} hq (by positivity : 0 < 6*K+A) hrate J
  let D := max 1 (96 * Real.exp 1 / B t₀)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨2*F*D,by positivity,?_⟩
  intro Ω _ P _ N M hm v hpen hj L _ hL t u htu s b hs hw x W scores Q H X Y e
  have hb : 0 < b := hr.2.2.2.1 s hs
  have hspeed := Cell.speed_bounds (Cell.cell_inputs hm) .output 0
  have hv : v ≤ 96 * Real.exp 1 :=
    hspeed.2.trans_eq (by rw [abs_zero,add_zero,mul_one])
  have hvb : v ≤ D*b := hv.trans (((div_le_iff₀ (hr.2.2.2.1 t₀ le_rfl)).mp
    (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left
      (hr.2.2.2.2.1 le_rfl hs hs) (zero_le_one.trans hD)))
  have h : ringJoin P N M L B v K d := by
    intro t' u' htu' z y hy hl l w I J hi
    obtain ⟨hn,hlow,hring⟩ := hjoin Ω P N M hm hpen hj t' u' htu' z y hy hl
    obtain ⟨mg,_,he,_,_⟩ := hring L hL hi
    refine le_trans (le_of_eq ?_) hlow
    rw [measureReal_compl₀ hn]
    exact (measureReal_compl (μ:=P) mg).trans
      (congrArg (fun p => P.real univ - ENNReal.toReal p) he)
  have ht (j : ℕ) (hj' : J ≤ j) :
      P.real {ω | ¬ controlled x b (v*s) (D*b*4^j) (W ω)} ≤
        (6*K+A) * Real.exp (-(r*j)) := by
    obtain ⟨y,hy,ht,hk,hg,hl,he⟩ := hJ j hj'
    exact interval_tail ha hm rfl hpen h hr hK hd hA hL htu hs hw hD hvb x hy ht hk hg hl he
  rw [mul_assoc (2*F) D b]
  exact at_site (slice_meas L hm t u) (fun ω => window_fits hL (N ω) (M ω) t u)
    x (by positivity : 0 < D*b) ht (fun Z mz => hbound P Z _ mz (by positivity))

end TetrominoDeposition.Ring
