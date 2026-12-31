/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Vertical extensions
and weighted concatenation. Adapted from Shells.Costs.MiddlePlace and Steep and the finite bar
table of Sh.UprightPathsProofPay.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsTarget
public import TetrominoDeposition.Shells.Variables.Stay
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

/-- A connection on a full axis. Its cost uses physical reward. -/
def Reach (X : AxisZ) (v : ℝ) (a b : Layer) (i j : ℤ) (K : ℝ) : Prop :=
  ∃ p : History, p.Across X none a b ∧ p.start = i ∧ p.finish = j ∧ cost v p ≤ K

lemma earned {X : AxisZ} {p : History} (hp : p.Valid X none) : 0 ≤ pay p := by
  have table (e : Bool) : ∀ j ∈ Graphical.readers (Cell.cell e),
      0 ≤ Graphical.weight (1,e) 0 j := by cases e <;> decide
  have h : 0 ≤ Bar.historyReward p := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have ha := (hp.2.2.2.2.1 d hd).1
    cases he : d.tag with
    | none => simp [Bar.actionReward, he]
    | some z =>
      rw [Decision.Allowed, he] at ha
      rw [Bar.actionReward, he]
      exact table z.2 _ ha
  exact div_nonneg (by exact_mod_cast h) (by norm_num)

lemma staying {X : AxisZ} (hX : RegularAxis X) {a b : Layer}
    (ha : IsLayer none a) (hb : IsLayer none b) (hab : a ≤ b) (x : ℤ) (w : ℝ) :
    Reach X w a b x x (w * (time b - time a)) := by
  obtain ⟨p, ⟨hp, hs, hf⟩, -⟩ := Variables.stay hX ha hb hab x w
  refine ⟨p, hp, hs, hf, ?_⟩
  rw [cost, History.duration, hp.2.1, hp.2.2]
  exact sub_le_self _ (earned hp.1)

lemma reach_join {X : AxisZ} {w K K' : ℝ} {a b c : Layer} {x y z : ℤ}
    (h : Reach X w a b x y K) (h' : Reach X w b c y z K') :
    Reach X w a c x z (K+K') := by
  obtain ⟨p,hp,hx,hy,hK⟩ := h
  obtain ⟨q,hq,hy',hz,hK'⟩ := h'
  obtain ⟨h₁,h₂⟩ := Diameter.splice_two (CuttingPlanarity.cutting X) hp hq (hy.trans hy'.symm)
  refine ⟨p.join q,h₁,hx,h₂.trans hz,?_⟩
  refine le_trans (le_of_eq ?_) (add_le_add hK hK')
  have hpay : pay (p.join q) = pay p + pay q := by
    simp [pay, Bar.historyReward, History.join, add_div]
  rw [cost, cost, cost, hpay]
  simp only [History.duration,h₁.2.1,h₁.2.2,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
  ring

lemma prolong {X : AxisZ} (hX : RegularAxis X) {a b c d : Layer} {p : History}
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c) (hd : IsLayer none d)
    (hca : c ≤ a) (hbd : b ≤ d) (hp : p.Across X none a b) (w : ℝ) :
    Reach X w c d p.start p.finish
      (cost w p+|w| * ((time a-time c)+(time d-time b))) := by
  have h₁ := staying hX hc ha hca p.start w
  have h₂ := staying hX hb hd hbd p.finish w
  obtain ⟨q,hq,hs,hf,hq'⟩ := reach_join (reach_join h₁ ⟨p,hp,rfl,rfl,le_rfl⟩) h₂
  refine ⟨q,hq,hs,hf,hq'.trans ?_⟩
  have e₁ := mul_le_mul_of_nonneg_right (le_abs_self w) (sub_nonneg.mpr (time_mono hca))
  have e₂ := mul_le_mul_of_nonneg_right (le_abs_self w) (sub_nonneg.mpr (time_mono hbd))
  linarith only [e₁,e₂]

end TetrominoDeposition.Sh.Upright.Slab
