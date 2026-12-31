/-
Le Chen. An option path is replaced after the cut by a best ordinary continuation. It
keeps its site at the cut and loses at most 1 + R. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsReach
public import TetrominoDeposition.Shells.Interior.SpatialValid

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Shells.Interior (shiftPath shiftAxis)
open Graphical (Counts good Time)

variable {X : Cell.AxisZ} {o : ZeroOption} {p : History} {a c m : Layer}

lemma split_option (hp : p.Across X o a c) (hm : IsLayer o m) (h1 : a ≤ m) (h2 : m ≤ c) :
    (p.restrict a m).Across X o a m ∧ (p.restrict m c).Across X o m c ∧
    p.reward = (p.restrict a m).reward + (p.restrict m c).reward ∧
    (∀ u ∈ Icc a m, (p.restrict a m).site u = p.site u) ∧
    ∀ u ∈ Icc m c, (p.restrict m c).site u = p.site u := by
  obtain ⟨hv,rfl,rfl⟩ := hp
  obtain ⟨hA,hB,hC⟩ := CuttingPlanarity.cutting X
  obtain ⟨ha,has⟩ := hA p o hv _ _ hv.1 hm ⟨le_rfl,h1,h2⟩
  obtain ⟨hc,hcs⟩ := hA p o hv _ _ hm hv.2.1 ⟨h1,h2,le_rfl⟩
  have hj := hB p o hv m ⟨hm,h1,h2⟩
  have hf : (p.restrict p.first m).finish = p.site m := has m ⟨h1,le_rfl⟩
  have hr := (hC _ _ o ha.1 hc.1 rfl hf).2.1
  rw [hj] at hr
  exact ⟨ha,hc,hr,has,hcs⟩

lemma start_site (h : p.Across X o a c) : p.start = p.site a := by
  rw [← CuttingPlanarity.site_initial h.1,h.2.1]

/-- Change the first layer only. -/
def startAt (a : Layer) (p : History) : History := ⟨a,p.last,p.start,p.steps⟩

lemma extend_start (hp : p.Across X none (after 0) c) :
    (startAt (before 0) p).Across X none (before 0) c := by
  obtain ⟨⟨h1,h2,h3,h4,h5,h6⟩,hf,rfl⟩ := hp
  have h0 : before (0:ℝ) ≤ after 0 := (before_between.trans between_after).le
  rw [hf] at h3 h5 h6
  refine ⟨⟨.inl rfl,h2,h0.trans h3,h4,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨ha,hb,u,hu,hr⟩ := h5 d hd
    exact ⟨ha,hb,u,h0.trans hu,hr⟩
  · intro u v k hu hv hr
    refine h6 u v k ?_ hv hr
    obtain ⟨t,e,hL,rfl,rfl,rfl⟩ := required_ordinary.mp hr
    have ht : (0:ℝ) ≤ t := time_le hu
    exact PassageAgreement.after_le_before.mpr (lt_of_le_of_ne ht (zero_step hL).symm)

/-- A path around the cut in the coordinates of the price family. -/
def toPast (d : ℤ) (r : ℝ) (p : History) : History := shiftPath (-d) (movePath (-r) p)

lemma toPast_site (d : ℤ) (r : ℝ) (c : Layer) :
    (toPast d r p).site (moveLayer (-r) c) = p.site c + d := by
  rw [toPast,Interior.shift_site,movePath_site,sub_neg_eq_add]

lemma toPast_reward (d : ℤ) (r : ℝ) : (toPast d r p).reward = p.reward := by
  rw [toPast,Interior.shift_reward,movePath_reward]

lemma toPast_start (d : ℤ) (r : ℝ) : (toPast d r p).start = p.start + d := by
  change p.start - -d = _
  rw [sub_neg_eq_add]

namespace System

variable {s : System} {C R : ℝ}

lemma toPast_across (hA : s.Admissible) (hp : p.Across s.axis none a c)
    (h1 : before (-s.cut.1) ≤ a) (h2 : c ≤ before s.rest) :
    (toPast s.cut.2 s.rest p).Across (pastAxis s.counts s.bits) none
      (moveLayer (-s.rest) a) (moveLayer (-s.rest) c) := by
  have h : SameLaunches (-s.rest) a c s.axis
      (shiftAxis s.cut.2 (pastAxis s.counts s.bits)) := by
    intro t i e ha hc
    rw [Interior.shift_launch,← sub_eq_add_neg]
    exact (hA.reads t i e (time_le (h1.trans ha))
      (PassageAgreement.after_le_before.mp (hc.trans h2))).symm
  have := (Interior.shift_across (-s.cut.2)).mpr (movePath_across hp h)
  rwa [Interior.shift_inverse] at this

lemma rest_pos (hA : s.Admissible) : 0 < s.rest := sub_pos.mpr hA.time.2

lemma hor_pos (hA : s.Admissible) : 0 < s.hor := hA.time.1.trans hA.time.2

lemma hor_coe (hA : s.Admissible) : (s.hor.toNNReal:ℝ) = s.hor :=
  Real.coe_toNNReal _ (hor_pos hA).le

lemma rest_coe (hA : s.Admissible) : (s.rest.toNNReal:ℝ) = s.rest :=
  Real.coe_toNNReal _ (rest_pos hA).le

lemma rest_lt (hA : s.Admissible) : s.rest.toNNReal < s.hor.toNNReal := by
  rw [← NNReal.coe_lt_coe,hor_coe hA,rest_coe hA,rest]
  linarith [hA.time.1]

lemma left_zero (hA : s.Admissible) : before (-s.cut.1) ≤ before 0 :=
  before_le (by linarith [hA.time.1])

lemma zero_right (hA : s.Admissible) : after 0 ≤ before s.rest :=
  PassageAgreement.after_le_before.mpr (rest_pos hA)

/-- The part before the cut. -/
lemma arrive (hA : s.Admissible) (hp : p.Across s.axis o (before (-s.cut.1)) (before s.rest)) :
    ∃ q, Endpoints (pastAxis s.counts s.bits) none (before (-(s.hor.toNNReal:ℝ)))
        (before (-(s.rest.toNNReal:ℝ))) (p.start+s.cut.2) (p.site (before 0)+s.cut.2) q ∧
      q.reward = (p.restrict (before (-s.cut.1)) (before 0)).reward := by
  have h0 := left_zero hA
  obtain ⟨h1,-,-,h2,-⟩ := split_option hp (.inl rfl) h0
    ((before_between.trans between_after).le.trans (zero_right hA))
  have h3 := toPast_across hA (outer_ordinary h1 (.inl le_rfl)) le_rfl
    ((before_between.trans between_after).le.trans (zero_right hA))
  have e1 : moveLayer (-s.rest) (before (-s.cut.1)) = before (-(s.hor.toNNReal:ℝ)) := by
    rw [moveLayer_before,hor_coe hA,rest]; congr 1; ring
  have e2 : moveLayer (-s.rest) (before 0) = before (-(s.rest.toNNReal:ℝ)) := by
    rw [moveLayer_before,rest_coe hA,zero_add]
  have e3 := toPast_site (p := p.restrict (before (-s.cut.1)) (before 0)) s.cut.2 s.rest (before 0)
  rw [h2 _ ⟨h0,le_rfl⟩] at e3
  rw [e1,e2] at h3
  rw [e2] at e3
  refine ⟨_,⟨h3,?_,?_⟩,toPast_reward _ _⟩
  · rw [toPast_start]
    have e4 : (p.restrict (before (-s.cut.1)) (before 0)).start = p.start := by
      rw [start_site h1,h2 _ ⟨le_rfl,h0⟩,← start_site hp]
    rw [e4]
  · rw [History.finish,h3.2.2]
    exact e3

/-- On the layers of the cut the site moves by at most two. -/
lemma zero_sites (hA : s.Admissible) (hp : p.Across s.axis o (before (-s.cut.1)) (before s.rest))
    {u : Layer} (h1 : before 0 ≤ u) (h2 : u ≤ after 0) :
    |p.site u - p.site (before 0)| ≤ 2 := by
  have hz : before (0:ℝ) ≤ after 0 := (before_between.trans between_after).le
  obtain ⟨-,h3,-,-,h4⟩ := split_option hp (.inl rfl) (left_zero hA) (hz.trans (zero_right hA))
  obtain ⟨h5,-,-,h6,-⟩ := split_option h3 (.inr (.inl rfl)) hz (zero_right hA)
  have h7 := (zero_piece h5.1 h5.2.1 h5.2.2).2 u
  rw [h6 u ⟨h1,h2⟩,h4 u ⟨h1,h2.trans (zero_right hA)⟩,start_site h5,h6 _ ⟨le_rfl,hz⟩,
    h4 _ ⟨le_rfl,hz.trans (zero_right hA)⟩] at h7
  exact h7

/-- The ordinary path with the same past, and its loss. -/
lemma compare (hA : s.Admissible) (hp : p.Across s.axis o (before (-s.cut.1)) (before s.rest))
    (hR : GradientsAt s.counts s.bits s.hor C R)
    (hx : |((p.site (before 0)+s.cut.2:ℤ):ℝ)| ≤ C*s.hor+5) :
    ∃ q, Whole s.counts s.bits s.hor.toNNReal q ∧ q.start = p.start+s.cut.2 ∧
      q.site (before (-(s.rest.toNNReal:ℝ))) = p.site (before 0)+s.cut.2 ∧
      (p.reward:ℝ) ≤ q.reward + 1 + R := by
  have hz : before (0:ℝ) ≤ after 0 := (before_between.trans between_after).le
  obtain ⟨-,h3,r1,-,h4⟩ := split_option hp (.inl rfl) (left_zero hA) (hz.trans (zero_right hA))
  obtain ⟨h5,h6,r2,h7,h8⟩ := split_option h3 (.inr (.inl rfl)) hz (zero_right hA)
  obtain ⟨q1,h9,r3⟩ := arrive hA hp
  have r4 := (zero_piece h5.1 h5.2.1 h5.2.2).1
  set p3 := (p.restrict (before 0) (before s.rest)).restrict (after 0) (before s.rest) with hp3
  -- the last part starts at a site near the cut
  have g1 := toPast_across hA (extend_start (outer_ordinary h6 (.inr le_rfl))) (left_zero hA) le_rfl
  have e2 : moveLayer (-s.rest) (before 0) = before (-(s.rest.toNNReal:ℝ)) := by
    rw [moveLayer_before,rest_coe hA,zero_add]
  have e3 : moveLayer (-s.rest) (before s.rest) = before (-((0:Time):ℝ)) := by
    rw [moveLayer_before]; simp
  rw [e2,e3] at g1
  have g2 : p3.start = p.site (after 0) := by
    rw [start_site h6,h8 _ ⟨le_rfl,zero_right hA⟩,h4 _ ⟨hz,zero_right hA⟩]
  have g3 := reward_le_pval hA.good (bot_le : (0:Time) ≤ s.rest.toNNReal) ⟨g1,rfl,rfl⟩
  have g4 := g3.trans (pval_le_sMax hA.good _ _)
  rw [toPast_reward,toPast_start] at g4
  change ((p3.reward:ℝ):WithBot ℝ) ≤ hMax s.counts s.bits s.rest.toNNReal (p3.start+s.cut.2) at g4
  have g5 := (hR s.cut.1 hA.time.1 hA.time.2 (p.site (before 0)+s.cut.2) (p3.start+s.cut.2) hx (by
    have := zero_sites hA hp hz le_rfl
    rw [g2]
    have e : p.site (after 0)+s.cut.2-(p.site (before 0)+s.cut.2) =
      p.site (after 0)-p.site (before 0) := by ring
    rw [e]; omega)).1
  have g6 := g4.trans g5
  obtain ⟨x,hx'⟩ := sMax_attained (b := s.bits) (hor := s.rest.toNNReal) hA.good
    (p.site (before 0)+s.cut.2)
  change hMax s.counts s.bits s.rest.toNNReal _ = _ at hx'
  change _ ≤ hMax s.counts s.bits s.rest.toNNReal _ + _ at g6
  rw [hx'] at g6
  have g7 : pval s.counts s.bits 0 s.rest.toNNReal x (p.site (before 0)+s.cut.2) ≠ ⊥ := by
    intro h
    rw [h,WithBot.bot_add] at g6
    exact absurd (le_bot_iff.mp g6) WithBot.coe_ne_bot
  obtain ⟨q2,h10,r5⟩ := pval_attained (s := 0) hA.good bot_le g7
  rw [r5] at g6
  have r6 : (p3.reward:ℝ) ≤ q2.reward + R := by exact_mod_cast g6
  obtain ⟨h11,r7,h12⟩ := join_at h9 h10
  refine ⟨_,whole_iff.mpr h11.1,h11.2.1,h12,?_⟩
  rw [r7,r1,r2,r3]
  push_cast
  have : ((p.restrict (before 0) (before s.rest)).restrict (before 0) (after 0)).reward ≤ (1:ℝ) := by
    exact_mod_cast r4
  linarith

end System

end TetrominoDeposition.Exchange
