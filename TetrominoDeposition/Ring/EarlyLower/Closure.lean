/-
Le Chen. Column and mean lower bounds in the early range. Book L:rc-early, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Window
public import TetrominoDeposition.Ring.ConditionalReturn.Closure
public import TetrominoDeposition.Ring.ShiftLow.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Early Returns Intervals

/-- Step 1 of L:rc-early. Use the fourth moment of the return estimate
to choose the drop in the translated shortfall before fixing the clocks. -/
theorem earlyLower.{u} : EarlyLower.{u} := by
  intro α ha
  obtain ⟨exist,hreturn⟩ := conditionalReturn.{u} α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc C p hC hp δ t₁ q hδ hq
  obtain ⟨F,hF,hret⟩ := hreturn B t₀ a R A c hr hA hc C p 4 hC hp (by norm_num)
  obtain ⟨S,η,hS,hη,hshift⟩ := (shiftLow.{u} α ha).2 B t₀ a R A c hr hA hc
    δ t₁ q hδ hq 2 (F+1) (by norm_num) (by linarith)
  refine ⟨S,Real.sqrt (η/2),2*F,hS,by positivity,by positivity,?_⟩
  intro Ω _ P _ N M hm v hpen hj hshort L _ hL t u htu s b hs hw H X Y X₀ Y₀
  have ht := hS.trans hs
  have hb : 0 < b := hr.2.2.2.1 s ht
  have hL' : 3 ≤ L := by omega
  let h := v*s - (F+1)*b
  have cols (x : ZMod L) : MemLp (fun ω => H ω x) 4 P ∧
      h+b ≤ ∫ ω, H ω x ∂P ∧
      lpNorm (fun ω => H ω x - ∫ ξ, H ξ x ∂P) 4 P ≤ 2*F*b := by
    obtain ⟨_,_,_,_,hy,hbnd⟩ := hret Ω P N M hm hpen hj L hL' t u htu ht hw x.val
    simp only [ENNReal.ofReal_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val] at hy hbnd
    rw [show h+b = v*s - F*b by unfold h; ring, mul_assoc]
    exact centre_fourth (X := fun ω => H ω x) (v*s) (F*b) hy
      ((le_add_of_nonneg_left lpNorm_nonneg).trans hbnd)
  have events (z : ℤ) : ∃ E : Set Ω, MeasurableSet E ∧ η ≤ P.real E ∧
      ∀ ω ∈ E, ∀ x : ZMod L, |(x.val:ℝ) - z| ≤ 2*b^2 → H ω x ≤ h := by
    obtain ⟨me,hp',_⟩ := hshift Ω P N M hm hpen hshort L hL t u htu hs z
    refine ⟨_,me,hp',?_⟩
    intro ω hg x hx
    change lowBand (sliceWord L (N ω) (M ω) t u) z (2*b^2) h at hg
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
      hg x.val (by simpa only [Int.cast_natCast] using hx)
  obtain ⟨mh,hy,hxv,hyv⟩ := window_bounds hm hL' t u hb hη hw (h := h)
    (fun x => (cols x).1) (fun x => (cols x).2.1) events
  obtain ⟨hx,hxf⟩ := second_fourth (cols 0).1
  obtain ⟨hy₀,hyf⟩ := second_fourth hy
  exact ⟨mh,(cols 0).1,hy,hx,hy₀,hxv,hxf,(cols 0).2.2,hyv,hyf⟩

end TetrominoDeposition.Ring
