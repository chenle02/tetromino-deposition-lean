/- Le Chen. III.3, Chapter 20. Adapted from Shells.Costs.MiddlePlace and Steep for the anchor
reward and one pair of clock laws. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.PartsTarget
public import TetrominoDeposition.Sh.AnchorCrossings.Pay
public import TetrominoDeposition.Shells.Costs.Steep

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.Crossing.Slab
open Shells
open Cell (AxisZ)
open Variables (Scales kappa Shape)
open Refill (cost)
open Diameter (splice_two)
open Costs (layer_mono)

/-- Two connections, one after the other. -/
lemma link_join {X : AxisZ} {w K K' : ℝ} {a b c : Layer} {x y z : ℤ}
    (h : Link X w a b x y K) (h' : Link X w b c y z K') :
    Link X w a c x z (K+K') := by
  obtain ⟨p,hp,hx,hy,hK⟩ := h
  obtain ⟨q,hq,hy',hz,hK'⟩ := h'
  obtain ⟨h₁,h₂⟩ := splice_two (CuttingPlanarity.cutting X) hp hq (hy.trans hy'.symm)
  refine ⟨p.join q,h₁,hx,h₂.trans hz,?_⟩
  refine le_trans (le_of_eq ?_) (add_le_add hK hK')
  simp only [cost,History.duration,splice_join_pay,h₁.2.1,h₁.2.2,hp.2.1,hp.2.2,
    hq.2.1,hq.2.2]
  ring

lemma wait_cost {X : AxisZ} {a b : Layer} {p : History} (h : p.Across X none a b) (w : ℝ) :
    cost w p ≤ w * (time b - time a) := by
  rw [cost,History.duration,h.2.1,h.2.2]
  exact sub_le_self _ (Nat.cast_nonneg _)

/-- Stay at the first and at the last site. -/
lemma prolong {X : Cell.AxisZ} (hX : RegularAxis X) {a b c d : Layer} {p : History}
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c) (hd : IsLayer none d)
    (hca : c ≤ a) (hbd : b ≤ d) (hp : p.Across X none a b) (w : ℝ) :
    Link X w c d p.start p.finish
      (cost w p+|w| * ((time a-time c)+(time d-time b))) := by
  obtain ⟨q₁,⟨h₁,s₁,f₁⟩,-⟩ := Variables.stay hX hc ha hca p.start w
  obtain ⟨q₂,⟨h₂,s₂,f₂⟩,-⟩ := Variables.stay hX hb hd hbd p.finish w
  obtain ⟨q,hq,hs,hf,hq'⟩ := link_join (link_join ⟨q₁,h₁,s₁,f₁,wait_cost h₁ w⟩
    ⟨p,hp,rfl,rfl,le_rfl⟩) ⟨q₂,h₂,s₂,f₂,wait_cost h₂ w⟩
  refine ⟨q,hq,hs,hf,hq'.trans ?_⟩
  have e₁ := mul_le_mul_of_nonneg_right (le_abs_self w)
    (sub_nonneg.mpr (layer_mono hca))
  have e₂ := mul_le_mul_of_nonneg_right (le_abs_self w)
    (sub_nonneg.mpr (layer_mono hbd))
  linarith only [e₁,e₂]

end TetrominoDeposition.Sh.Crossing.Slab
