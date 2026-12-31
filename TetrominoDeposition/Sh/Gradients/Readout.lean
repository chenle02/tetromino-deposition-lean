/-
Le Chen. I12c. Read the normalized family on quiet cuts. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Layers
public import TetrominoDeposition.Exchange.WitnessCap

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {G : Set Ω} {ζ α C₅ P₅ D₀ : ℝ} {k : ℕ} {l : Ordered.Offers}
  {ω : Ω}

local notation "F" => uprightFamily N S.B ζ α G

def experiment (k : ℕ) (ζ α : ℝ) (l : Ordered.Offers) : Data :=
  ⟨k,((k:ℝ)^(1+ζ)).toNNReal,α,l⟩

lemma horizon (k : ℕ) (ζ α : ℝ) (l : Ordered.Offers) :
    ((experiment k ζ α l).H:ℝ) = (k:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by positivity)

lemma allowed (hk : 1 ≤ k) (hζ : ζ ∈ Ioo (0:ℝ) (1/2))
    (ha : α ∈ Icc 0 (eta S/4)) (hl : l.allowed k (S.W k) α) :
    (experiment k ζ α l).Allowed S 4 (1/4) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨h,?_,?_,ha,hl.1,fun i => ⟨(hl.2 i).1,?_,(hl.2 i).2.2⟩⟩
  · rw [horizon]
    change (k:ℝ) ≤ _
    conv_lhs => rw [← Real.rpow_one (k:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hζ.1])
  · rw [horizon]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith [hζ.2])
  · change 1/4*(k:ℝ)^(-α)*S.W k ≤ _
    exact (show 1/4*(k:ℝ)^(-α)*S.W k = (k:ℝ)^(-α)*S.W k/4 by ring).le.trans (hl.2 i).2.1

lemma readout (U : PriceUnits) (hg : Exchange.GoodSet P N (fun _ _ => true) ζ G)
    (hw : ω ∈ G) (hl : l.allowed k (S.W k) α) :
    let d := experiment k ζ α l
    let s := (F).sample k l
    ∀ᵐ o ∂(F).ν k,
      let w := d.atCut (N ω) o
      w.Quiet ∧ s.weight o ω = w.data.X o.2 + w.Y ∧ s.price o ω = w.data.X o.2 ∧
      s.meeting o ω = w.Y ∧ s.reach ω = w.reach ∧ s.steps ω = w.depth ∧
      (∀ L : ℝ, 0 < L → s.capped L o ω = w.data.XL o.2 L) ∧
      ∀ D, Bar.countedAt (N ω) d.H d.H (uprightOffers l) D ⌊o.1⌋ o.2 →
        ((⌊o.1⌋,o.2),ω) ∈ s.counted D := by
  have hn := hg.2.2.1 ω hw
  let d := experiment k ζ α l
  have he : (d.H:ℝ) = (k:ℝ)^(1+ζ) := horizon k ζ α l
  filter_upwards [Exchange.Weights.cut_ae hn 1 ((k:ℝ)^(1+ζ))] with o ho
  rw [← he] at ho
  let w := d.atCut (N ω) o
  have hq : w.Quiet := ⟨hn,⟨ho.1,ho.2.1⟩,fun i => (hl.2 i).1,ho.2.2⟩
  have h := (U _ hn w.r d.H (Witness.cut_range hq).2.le l o).2.2
  have re := h.1
  have rc := h.2
  unfold Witness.Datum.r at re rc
  simp only [w,Data.atCut] at re rc
  rw [he] at re rc
  refine ⟨hq,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [uprightFamily,Bar.barFamily,Exchange.Sample.weight,ite_eq_left hw,
      Witness.Datum.data,Witness.Datum.Y,Witness.Datum.reach,Witness.Datum.depth,
      Witness.Datum.r,Data.atCut,horizon]
  · exact congrArg (· + _) re
  · exact re
  · rfl
  · rfl
  · rfl
  · exact rc
  · exact fun _ h => ⟨hw,h⟩

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
