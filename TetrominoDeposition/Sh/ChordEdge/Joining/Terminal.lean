/-
Le Chen. P:sh-chord B2. The final unplanned interval pays for depth as well as reach. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Gluing
public import TetrominoDeposition.Sh.ChordEdge.Joining.Mean
public import TetrominoDeposition.Sh.ChordEdge.Joining.Two

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

open Link.MarkReplace

omit [IsProbabilityMeasure μ] in
lemma depth (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hr : 0 < r)
    (hH : 0 < H) (he : 96*Real.exp 1 / chordClock μ ≤ H*η) :
    AtLeast P (1-η) fun ω => good (N ω) ∧ exactDepth (N ω) ∧
      4 * (scoreDepth (N ω) 0 (initialWindow (chordTime μ r)) .output : ℝ) ≤ H*r := by
  let w := initialWindow (chordTime μ r)
  let Z (ω : Ω) := 4 * (scoreDepth (N ω) 0 w .output : ℝ)
  obtain ⟨hi,hb,_⟩ := (full_depth h.1 0 w .output).2.2
  have hi' : Integrable Z P := hi.const_mul 4
  have hz : (∫ ω, Z ω ∂P) ≤ H*r*η := by
    unfold Z
    rw [integral_const_mul]
    rw [show w.val.2 = chordTime μ r from rfl,Boxes.duration hμ hr.le,
      show w.val.1 = 0 from rfl,NNReal.coe_zero,sub_zero] at hb
    refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    calc
      _ = (96*Real.exp 1 / chordClock μ)*r := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right he hr.le).trans_eq (by ring)
  have hu := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => show 0 ≤ Z ω by unfold Z; positivity) hi' (H*r)
  refine AtLeast.of_outer (S:={ω | H*r ≤ Z ω}) ?_ ?_
  · rw [sub_sub_cancel]
    exact le_of_mul_le_mul_left (hu.trans hz) (by positivity)
  filter_upwards [search_event h.1] with ω hw
  exact fun hn => ⟨hw.1,hw.2,(lt_of_not_ge hn).le⟩

lemma reach_event (hμ : 0 < chordClock μ) (h : Inputs μ P N B)
    (hr : 1 ≤ r) (hδ : 0 < δ) (he : 4*Real.sqrt r ≤ δ*r*η) :
    AtLeast P (1-η) fun ω =>
      (1-δ)*r ≤ radius μ N B r chordRight ω ∧
      (1-δ)*r ≤ radius μ N B r chordLeft ω := by
  let R := radius μ N B r chordRight
  let L := radius μ N B r chordLeft
  have hR : Radius P r R := radius_bounds hμ h hr (.inl rfl)
  have hL : Radius P r L := radius_bounds hμ h hr (.inr rfl)
  let Z := fun ω => |R ω-r| + |L ω-r|
  have hi : Integrable Z P := hR.gap.add hL.gap
  have hu := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => show 0 ≤ Z ω by unfold Z; positivity) hi (δ*r)
  have hz : (∫ ω, Z ω ∂P) ≤ δ*r*η := by
    unfold Z
    rw [integral_add hR.gap hL.gap]
    linarith [hR.fluct,hL.fluct]
  refine AtLeast.of_outer (S:={ω | δ*r ≤ Z ω}) ?_ (ae_of_all _ ?_)
  · rw [sub_sub_cancel]
    exact le_of_mul_le_mul_left (hu.trans hz) (by positivity)
  intro ω hw
  have hh : |R ω-r| + |L ω-r| < δ*r := lt_of_not_ge hw
  exact ⟨by change _ ≤ R ω; linarith [neg_le_abs (R ω-r),abs_nonneg (L ω-r)],
    by change _ ≤ L ω; linarith [neg_le_abs (L ω-r),abs_nonneg (R ω-r)]⟩

lemma last_reward {n : Counts} {b : Marks} (hn : good n) (hd : exactDepth n) {x : ℤ}
    (hx : x ∈ chordReach n b t 0) (hh : 4*(scoreDepth n 0 (initialWindow t) .output:ℝ) ≤ H*r) :
    ((-⌊H*r⌋ : ℤ) : WithBot ℤ) ≤ passage n b 0 t x 0 := by
  obtain ⟨q,hq,cs,hc⟩ := optimal_weight hn zero_le hx
  have hs := route_bounds _ _ _ _ _ _ _ _ hc
  have hl : cs.length ≤ scoreDepth n 0 (initialWindow t) .output :=
    (hd .output outputs inputs 0 t zero_le 0 cs.length).mp (hs.2.2 .output).1
  have hb : -q ≤ 4 * (scoreDepth n 0 (initialWindow t) .output:ℤ) := by
    have := (neg_le_abs q).trans hs.2.1
    omega
  rw [hq,WithBot.coe_le_coe,neg_le,Int.le_floor]
  exact le_trans (by exact_mod_cast hb) hh

end TetrominoDeposition.Sh.ChordEdge.Joining
