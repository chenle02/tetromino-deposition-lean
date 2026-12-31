/-
Le Chen. T:sh-order, I11c. Upright A3, from the hypotheses. Book, Chapter 20. The order of
choices adapts Shells.Common.Proof.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.BarModel
public import TetrominoDeposition.Sh.UprightAddition.Gain
public import TetrominoDeposition.Sh.UprightAddition.Free
public import TetrominoDeposition.Sh.UprightAddition.Levels
public import TetrominoDeposition.Sh.UprightAddition.Draw
public import TetrominoDeposition.Shells.Insertion.Proof
public import TetrominoDeposition.Shells.LineInput.Closure
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh

open Graphical Shells
open Shells.Variables (Scales)
open Upright.Trace.Meet

universe u

namespace Upright.Addition

/-- First choose the level in one realization, then transport just the two measure bounds to the
caller's realization. The supplied rule on that space can be any rule satisfying the laws. -/
lemma shared {read : Insertion.Reader} (hex : Insertion.Extraction read)
    (hp : UprightPaths.{u}) (S : Scales) (g : ℝ → ℝ) (phys : S.Physical g)
    (speed : Speed.{u} g) (force : ForceBounds.{u} S (g 0))
    (free : FreeTimes.{u} S (g 0)) : Shared.{u} read S (g 0) := by
  obtain ⟨Ω₀,_,P₀,_,N₀,_,h₀⟩ := Cell.bits_exist.{u} 1
  have hc : Clocks P₀ N₀ := h₀.1
  have hv := speed.2.2.1
  let D : A3.Supply (Ω₀ × Ω₀) := {
    toModel := model hc
    pay := quarters
    cut := fun X hx => (lineInput.{u}.2.1 X hx).1
    v := g
    speed := hv
    S := S
    physical := phys
    clocks := clock_law hc
    gain := gain hp hc phys force
    free := moment hp hc free
    uses := usage hc hv }
  intro m ξ hm hξ
  obtain ⟨K,hK,h⟩ := A3.select_levels D hm hξ
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with r hr
  obtain ⟨hw,hB,b,L,hb,ht,hL,he⟩ := hr
  refine ⟨b,L,hb,ht,hL,?_⟩
  intro t y
  obtain ⟨x,hx,hl,hfit⟩ := he t y
  refine ⟨x,hx,hl,?_⟩
  intro Ω _ P _ N hn _ _ _ k hk
  change A3.Fit quarters (pairLaw P₀ N₀) (g 0) (S.B r) (S.W r) m ξ K t y b L x at hfit
  rw [pairLaw_eq hc hn] at hfit
  have R : A3.Rules (model hn) (g 0) read k :=
    ⟨hex,hv,hk.1,hk.2.1,fun q hq => hk.2.2 Unit (Common.single q) (fun _ => hq)⟩
  have ht' := A3.change_at R hb ht hw hm hB hK hx hl hfit
  have eq : A3.Requirements quarters (g 0) (S.B r) (S.W r) m t y b L x =
      Requirements (g 0) (S.B r) (S.W r) m t y b L x :=
    funext fun X => propext (requirements_iff _ _ _ _ _ _ _ _ _ X)
  unfold A3.Change at ht'
  rw [eq] at ht'
  exact ht'

end Upright.Addition

/-- The upright translated addition kernel and common launch estimate.
The reader is chosen before the clocks, the physical scale or the speed. -/
theorem uprightAddition : UprightAddition.{u} := by
  obtain ⟨read,hex,hins⟩ := Insertion.translatedInsertion.{u}
  refine ⟨read,hex,?_,Upright.Addition.shared hex⟩
  intro Ω _ P _ N h _ _
  obtain ⟨hlaw,k,hk,hf⟩ := hins 1 zero_lt_one Ω P N (fun _ => full) (edge_clocks h)
  exact ⟨k,hlaw,hk,hf⟩

end TetrominoDeposition.Sh
