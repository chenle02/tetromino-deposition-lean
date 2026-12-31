/-
Le Chen. Matching increments determine every ordinary launch, including the two faces. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.RepresentativeSlab

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ RecordZ Tag)
open Graphical (Time)
open scoped Topology

lemma axis_trace {X : AxisZ} (hx : RegularAxis X) (b : Bool) : Trace (side b X) := by
  rcases hx with ⟨n,m,u,v,hn,hm,rfl⟩
  cases b
  · exact trace_store hm v
  · exact trace_store hn u

lemma at_crop (I : Band) (x : RecordZ) (p : Tag) {u : Time}
    (hl : (inner I).toNNReal ≤ u) (hu : u ≤ (outer I).toNNReal) :
    crop I x p (u - (inner I).toNNReal) = x p u - x p (inner I).toNNReal := by
  rw [outer_nn,add_comm] at hu
  rw [crop,min_eq_left (tsub_le_iff_right.mpr hu),add_tsub_cancel_of_le hl]

lemma channel_value {x : RecordZ} (h : Trace x) (p : Tag) (t : Time) :
    (channel x p.1 p.2 t : ℤ) = x p t :=
  Int.toNat_of_nonneg ((h p).1.ge.trans ((h p).2.1 zero_le))

lemma jump_match {I : Band} {x y : RecordZ} (hx : Trace x) (hy : Trace y)
    {p : Tag} (he : crop I x p = crop I y p) {t : Time}
    (hl : (inner I).toNNReal < t) (hu : t ≤ (outer I).toNNReal) :
    Graphical.ring (fun i => channel x i p.2) p.1 t ↔
      Graphical.ring (fun i => channel y i p.2) p.1 t := by
  have hlt : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨_,hl⟩
  have hv (f : Time → ℕ) (hm : Monotone f) :
      ∀ᶠ u in 𝓝[<] t, f u = leftLim f t :=
    (hm.tendsto_leftLim t).eventually (show ∀ᶠ a in 𝓝 (leftLim f t), a = leftLim f t by simp)
  obtain ⟨u,⟨hau,hut⟩,ex,ey⟩ :=
    ((show ∀ᶠ u in 𝓝[<] t, u ∈ Ioo (inner I).toNNReal t from Ioo_mem_nhdsLT hl).and
      ((hv _ (channel_mono hx p.1 p.2)).and (hv _ (channel_mono hy p.1 p.2)))).exists
  have diff (r : Time) (a : (inner I).toNNReal ≤ r) (b : r ≤ (outer I).toNNReal) :
      (channel x p.1 p.2 r : ℤ) - x p (inner I).toNNReal =
        (channel y p.1 p.2 r : ℤ) - y p (inner I).toNNReal := by
    rw [channel_value hx p,channel_value hy p,← at_crop I x p a b,← at_crop I y p a b,he]
  have hu' := diff u hau.le (hut.le.trans hu)
  have ht' := diff t hl.le hu
  unfold Graphical.ring
  rw [← ex,← ey]
  apply and_congr_right'
  change channel x p.1 p.2 u < channel x p.1 p.2 t ↔ channel y p.1 p.2 u < channel y p.1 p.2 t
  omega

lemma on_sign {I : Band} {t : ℝ} (hl : left I < t) (hu : t < right I) :
    inner I < |t| ∧ |t| ≤ outer I ∧
      ∀ X : AxisZ, (if 0 < t then X.1 else X.2) = side I.1 X := by
  have h0 := inner_nonneg I
  unfold left at hl
  unfold right at hu
  by_cases hi : I.1 = true
  · rw [ite_eq_left hi] at hl hu
    have ht := h0.trans_lt hl
    simp [hi, ht, abs_of_pos ht, hl, hu.le]
  · rw [ite_eq_right hi] at hl hu
    have ht : t < 0 := by linarith
    rw [abs_of_neg ht]
    exact ⟨by linarith,by linarith,fun X => by simp [side,hi,ht.not_gt]⟩

lemma match_launch {I : Band} {X Y : AxisZ} {w : ℝ} (he : Matches I w X Y)
    (hx : RegularAxis X) (hy : RegularAxis Y) (cx : Clear I X) (cy : Clear I Y)
    {t : ℝ} {z : Tag} (hl : left I ≤ t) (hu : t ≤ right I) (hz : |(z.1:ℝ)| ≤ w) :
    Launch X t z ↔ Launch Y t z := by
  rcases hl.eq_or_lt with rfl|hl
  · exact iff_of_false (cx z).1 (cy z).1
  rcases hu.eq_or_lt with rfl|hu
  · exact iff_of_false (cx z).2 (cy z).2
  obtain ⟨ha,hb,hs⟩ := on_sign hl hu
  have hpos := (inner_nonneg I).trans_lt ha
  unfold Launch
  rw [hs X,hs Y]
  exact jump_match (axis_trace hx I.1) (axis_trace hy I.1) (he z hz)
    ((Real.toNNReal_lt_toNNReal_iff hpos).mpr ha) (Real.toNNReal_mono hb)

end TetrominoDeposition.Shells.Variables
