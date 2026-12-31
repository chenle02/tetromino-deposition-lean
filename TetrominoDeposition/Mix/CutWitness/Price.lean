/-
Le Chen. The price at a cut is at most 16 P_o^2 in sticky units, and a
cut with weight is near a reached site. Pathwise, at every horizon. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutWitnessTarget
public import TetrominoDeposition.Exchange.WitnessCap

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.CutWitness

open Ages (Diagram)
open Exchange Exchange.Weights

variable {S : Type*} [MeasurableSpace S]

lemma root_pos (X : Diagram S) : 0 < X.d := Real.sqrt_pos.2 X.pos

lemma root_sq (X : Diagram S) : X.d ^ 2 = X.α := Real.sq_sqrt X.pos.le

/-- P_o contains each of the differences. -/
lemma le_cutRange (X : Diagram S) (ω : S) (r : Graphical.Time) {y z : ℤ}
    (h : y ∈ Finset.Icc (z-2) (z+2)) :
    2 * X.d + X.d * |cont (X.N ω) (X.B ω) r y - cont (X.N ω) (X.B ω) r z| ≤ cutRange X ω r z := by
  unfold cutRange
  exact add_le_add le_rfl (Finset.le_sup' (fun y => X.d *
    |cont (X.N ω) (X.B ω) r y - cont (X.N ω) (X.B ω) r z|) h)

lemma cutRange_pos (X : Diagram S) (ω : S) (r : Graphical.Time) (z : ℤ) : 0 < cutRange X ω r z := by
  have h := le_cutRange X ω r (y := z) (z := z) (by simp)
  have := root_pos X
  simp only [sub_self,abs_zero,mul_zero,add_zero] at h
  linarith

/-- The differences at the neighbors of the cut, in physical height. -/
lemma flat_cutRange (X : Diagram S) (ω : S) (r : Graphical.Time) (z : ℤ) :
    Flat (X.N ω) (X.B ω) r z (cutRange X ω r z / X.d) := by
  have hd := root_pos X
  have h (y : ℤ) (hy : y ∈ Finset.Icc (z-2) (z+2)) :
      |cont (X.N ω) (X.B ω) r y - cont (X.N ω) (X.B ω) r z| ≤ cutRange X ω r z / X.d := by
    rw [le_div_iff₀ hd,mul_comm]
    linarith [le_cutRange X ω r hy]
  refine ⟨h _ (Finset.mem_Icc.2 ⟨by omega,by omega⟩),?_⟩
  rw [abs_sub_comm]
  exact h _ (Finset.mem_Icc.2 ⟨by omega,by omega⟩)

/-- The sticky price at a cut. -/
lemma price_cut (X : Diagram S) {ω : S} (hn : Graphical.good (X.N ω)) (r hor : Graphical.Time)
    (l : Ordered.Offers) (o : Cut) :
    X.α * ∫ bp in PriceSample.priceSet (X.N ω) (X.B ω) r hor l o,
      PriceSample.priceInt (X.N ω) (X.B ω) r hor l o bp ≤ 16 * cutRange X ω r o.2 ^ 2 := by
  have hd := root_pos X
  have h := price_le (l := l) (hor := hor) hn (div_nonneg (cutRange_pos X ω r o.2).le hd.le)
    (flat_cutRange X ω r o.2)
  calc _ ≤ (X.α : ℝ) * (16 * (cutRange X ω r o.2 / X.d) ^ 2) :=
        mul_le_mul_of_nonneg_left h X.pos.le
    _ = _ := by
      rw [← root_sq X]
      field_simp

/-- L:mix-witness, first part. -/
theorem cutPrice.{v} : CutPrice.{v} := by
  intro S _ X hor good hG n l _
  filter_upwards [hG.2.1] with ω hω
  have hn := hG.2.2.1 ω hω
  filter_upwards [cut_ae hn X.α (hor n)] with o ho
  obtain ⟨h0,h1,h2⟩ := ho
  simp only [stickyFamily,priceFamilyP,Sample.weight,ite_eq_left hω]
  refine ⟨price_cut X hn _ _ l o,meeting_le,fun h => ?_⟩
  have hN : ((hor n).toNNReal : ℝ) = hor n := Real.coe_toNNReal _ (by linarith)
  have hr : (hor n - o.1).toNNReal < (hor n).toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr (by linarith)
  have h3 := reached hn hr (weight_arrival hn h0 h1 h2 h)
  rw [hN] at h3
  linarith

end TetrominoDeposition.Mix.CutWitness
