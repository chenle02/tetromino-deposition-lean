/-
Le Chen. A usable panel produces one exterior test with the original price. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.VisitCenter
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter.Frame

open Cell (AxisZ)

variable {F : Frame} {X : AxisZ} {p : History} {j : ℤ} {i : ℕ}
  {f : Price} {floor : Option ℝ} {y s : ℝ}

lemma visit_panel_start (hF : F.Ready) (hp : slab F.a F.T X p)
    (hr : RangeCost F.S F.v F.s F.L p) (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R)
    (hi : i < F.m) : |((splicePanel p F.u F.t i).start:ℝ)-j*F.R| ≤ 2*F.R := by
  have hm := spliceFace_mono F.u (hF.s_pos.le.trans hF.t_ge)
  have ha := hm (Nat.zero_le i)
  rw [spliceFace_zero] at ha
  have hb := (hm hi.le).trans (splice_before_lt_after _).le
  have he := visit_radius hF hp hr (d := spliceFace F.u F.t i) (.inl rfl) ⟨ha,hb⟩
  change |(p.site (spliceFace F.u F.t i):ℝ)-j*F.R| ≤ 2*F.R
  rw [abs_le] at he hj ⊢
  constructor <;> linarith

lemma visit_bridge (hF : F.Ready) (hX : Cutting X) (hp : Scores (slab F.a F.T X) f p y)
    (hr : RangeCost F.S F.v F.s F.L p) (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R)
    (hc : Clears F.a F.T f (F.box j) floor X s) (hy : s-y ≤ F.S.B F.s)
    (hi : i < F.m) (hd : |((splicePanel p F.u F.t i).displacement:ℝ)| ≤ F.K*F.W)
    (hk : -(F.K*F.b) ≤ (splicePanel p F.u F.t i).cost F.v) :
    ∃ k : ℤ, (i,k) ∈ F.tests ∧ F.bridge f floor j (i,k) X := by
  rw [History.displacement,Int.cast_sub] at hd
  obtain ⟨k,htest,hstart,hend⟩ := trials_cover hF.W_pos hF.wide hi
    (visit_panel_start hF hp.1 hr hj hi) hd
  obtain ⟨hp,r,hprice,rfl⟩ := hp
  have ht := hF.s_pos.le.trans hF.t_ge
  have hw := visit_within hF hp
  have hwi := splicePanel_within ht hw hi
  obtain ⟨hl,hls,hlf,hq,hqs,hqf⟩ := splice_outer hX hp (.inl rfl) (.inl rfl) hwi
  have he := splice_reward hX hp.1 (.inl rfl) (.inl rfl) hwi
  have hlast : before (F.u+i*F.t+F.t) = spliceFace F.u F.t (i+1) := by
    unfold spliceFace
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
  refine ⟨k,htest,_,p.restrict (spliceFace F.u F.t (i+1)) p.last,hl,?_,?_,?_,r,?_,hc.mono ?_⟩
  · change History.Across _ X none (before (F.u+i*F.t+F.t)) (after (F.a+F.T))
    rw [hlast]
    exact hq
  · rw [hlf]
    exact hstart
  · rw [hqs]
    rw [splicePanel_end hX hp.1 ht hw hi] at hend
    exact hend
  · rwa [hls,hqf]
  · have hpanel := (splice_panels hX hp.1 ht hw F.v).1 i hi
    rw [History.cost,panel_duration_gain hpanel] at hk
    unfold splicePanel at hk
    rw [he,Int.cast_add,Int.cast_add] at hy
    linarith only [hk,hy,hF.visit_gap,hF.sB]

end TetrominoDeposition.Shells.Diameter.Frame
