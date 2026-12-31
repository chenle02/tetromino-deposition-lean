/-
Le Chen. Deterministic part. P:tt-witness at one cut of positive weight, under the bound
R for the gradients up to the sites reached. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WitnessCap

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample PriceTable
open Graphical (Counts good Time ring)

variable {n : Counts} {b : Cell.Bits} {N R C D s : ℝ} {l : Ordered.Offers} {o : Cut}

/-- Paths at a cut are counted at a rational cut shortly before, in the same unit. -/
lemma counted_of_paths (h : PathsAt n b N l o s) (h0 : 0 < o.1) (h1 : o.1 < N)
    (hi : (⌊o.1⌋:ℝ) < o.1) (hs : s ≤ Real.log (2+N)^D) (hD : 1 ≤ Real.log (2+N)^D) :
    countedAt n b N.toNNReal N l D ⌊o.1⌋ o.2 := by
  obtain ⟨-,-,-,k,p,q,a1,a2,a3,a4,a5,a6,a7,-,-,-,-,a12,a13⟩ := h
  obtain ⟨u,hu,hU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((site_left a1.1 (-(N-o.1))).and (site_left a2.1 (-(N-o.1))))
  have hu' : u < -(N-o.1) := hu
  obtain ⟨t,t1,t2⟩ := exists_rat_btwn (show max (⌊o.1⌋:ℝ) (u+N) < o.1 from
    max_lt hi (by linarith))
  obtain ⟨t3,t4⟩ := max_lt_iff.mp t1
  have hf : (0:ℝ) ≤ ⌊o.1⌋ := by exact_mod_cast Int.floor_nonneg.mpr h0.le
  obtain ⟨e1,e2⟩ := hU (show -(N-(t:ℝ)) ∈ Ioo u (-(N-o.1)) from ⟨by linarith,by linarith⟩)
  have hl1 : before (-N) ≤ before (-(N-(t:ℝ))) := layer_mono (by linarith)
  have hl2 : before (-(N-(t:ℝ))) ≤ before (-(N-o.1)) := layer_mono (by linarith)
  have hl3 : before (-(N-o.1)) ≤ before (0:ℝ) := layer_mono (by linarith)
  refine ⟨t,t3.le,t2.trans (Int.lt_floor_add_one _),by linarith,by linarith,k,p,q,o.2+1,
    a1,a2,a3,a4,e1.trans a5,e2.trans a6,?_,?_,a12.trans hs,a13.trans hs⟩
  · have : |(o.2:ℝ)-((o.2+1:ℤ):ℝ)| = 1 := by push_cast; norm_num
    rw [this]; exact hD
  · -- a meeting of the shorter prefixes is a meeting of the longer ones
    have part {g : History} (hg : g.Across (pastAxis n b) none (before (-N)) (before (0:ℝ)))
        {m : Layer} (hm : IsLayer none m) (m1 : before (-N) ≤ m) (m2 : m ≤ before (0:ℝ)) :
        (g.restrict (before (-N)) m).Across (pastAxis n b) none (before (-N)) m ∧
          ∀ c ∈ Icc (before (-N)) m, (g.restrict (before (-N)) m).site c = g.site c := by
      obtain ⟨hv,hf',hl'⟩ := hg
      exact (CuttingPlanarity.cutting (pastAxis n b)).1 g none hv _ _ (.inl rfl) hm
        ⟨hf'.le,m1,m2.trans hl'.ge⟩
    obtain ⟨p1,p2⟩ := part a1 (.inl rfl) hl1 (hl2.trans hl3)
    obtain ⟨q1,q2⟩ := part a2 (.inl rfl) hl1 (hl2.trans hl3)
    obtain ⟨p3,p4⟩ := part a1 (.inl rfl) (hl1.trans hl2) hl3
    obtain ⟨q3,q4⟩ := part a2 (.inl rfl) (hl1.trans hl2) hl3
    rintro c ⟨⟨c0,c1,c2⟩,-,c5⟩
    have hc : c ∈ Icc (before (-N)) (before (-(N-(t:ℝ)))) :=
      ⟨p1.2.1.symm.le.trans c1,c2.trans p1.2.2.le⟩
    have hc' : c ∈ Icc (before (-N)) (before (-(N-o.1))) := ⟨hc.1,hc.2.trans hl2⟩
    refine a7 c ⟨⟨c0,p3.2.1.le.trans hc'.1,hc'.2.trans p3.2.2.ge⟩,
      ⟨c0,q3.2.1.le.trans hc'.1,hc'.2.trans q3.2.2.ge⟩,?_⟩
    exact (p4 c hc').trans ((p2 c hc).symm.trans (c5.trans ((q2 c hc).trans (q4 c hc').symm)))

/-- The set of prices is measurable up to null sets. -/
lemma price_null {r hor : Time} (hn : good n) :
    NullMeasurableSet (priceSet n b r hor l o) :=
  (price_section_meas (l := l) (b := b) (o := o) (hor := hor) hn (r:ℝ) hor rfl
    hor.2).1.nullMeasurableSet.congr (by rw [Real.toNNReal_coe])

lemma mA_coe {hor : Time} (hn : good n) : mABot n b hor l = ((mAVal n b hor l:ℝ):WithBot ℝ) := by
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (mABot_ne_bot_of_good (b := b) (hor := hor) hn l)
  rw [mAVal,← hu]; rfl

/-- P:tt-witness at one cut. -/
theorem cut_paths (hn : good n) (h0 : 0 < o.1) (h1 : o.1 < N)
    (hq : ∀ a, ¬ring n a (N-o.1).toNNReal) (hR : 0 ≤ R)
    (hG : GradientsAt n b N C R) (hC : reachVal n b N.toNNReal N l ≤ C*N)
    (h : 0 < (∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
      priceInt n b (N-o.1).toNNReal N.toNNReal l o bp) + meetCount n b N.toNNReal N l o) :
    (∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
      priceInt n b (N-o.1).toNNReal N.toNNReal l o bp) ≤ 16*(4+R)^2 ∧
    PathsAt n b N l o (5*R+5) ∧
    ∀ L, 5*R+5 ≤ L → (∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
      cappedInt n b (N-o.1).toNNReal N.toNNReal l o L bp) =
        ∫ bp in priceSet n b (N-o.1).toNNReal N.toNNReal l o,
          priceInt n b (N-o.1).toNNReal N.toNNReal l o bp := by
  have hN : (N.toNNReal:ℝ) = N := Real.coe_toNNReal _ (by linarith)
  have hz := (cap_at hn h0 h1 hq h).2
  set r := (N-o.1).toNNReal with hr
  have hr0 : 0 < r := Real.toNNReal_pos.mpr (by linarith)
  have hrh : r < N.toNNReal := (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr (by linarith)
  have near {x x' : ℤ} (hx : |(x:ℝ)| ≤ C*N+5) (hxx : |x'-x| ≤ 3) :
      cont n b r x' ≤ cont n b r x + R ∧ cont n b r x ≤ cont n b r x' + R := by
    have h2 := hG o.1 h0 h1 x x' hx hxx
    dsimp only at h2
    rw [cont_coe hn,cont_coe hn,← WithBot.coe_add,← WithBot.coe_add] at h2
    exact ⟨WithBot.coe_le_coe.mp h2.1,WithBot.coe_le_coe.mp h2.2⟩
  have hz1 : |(o.2:ℝ)| ≤ C*N+5 := by linarith
  have hF : Flat n b r o.2 R := by
    have a1 := near (x' := o.2-1) hz1 (by simp)
    have a2 := near (x' := o.2+1) hz1 (by simp)
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hGr : Gradient n b r (reachVal n b N.toNNReal N.toNNReal l) R := by
    intro x hx
    rw [hN] at hx
    exact (near (x' := x-1) (by linarith) (by simp)).2
  have paths (hP : (priceSet n b r N.toNNReal l o).Nonempty)
      (hA : mABot n b N.toNNReal l ≤ dA n b r N.toNNReal l o.2 + hMax n b r o.2 +
        ((5*R+5:ℝ):WithBot ℝ))
      (hJ : mJBot n b N.toNNReal l ≤ dJ n b r N.toNNReal l (o.2+1) + hMax n b r (o.2+1) +
        ((5*R+5:ℝ):WithBot ℝ)) : PathsAt n b N l o (5*R+5) :=
    paths_of_values hn (by linarith) h0.le hP hA hJ
  refine ⟨(price_le hn hR hF).trans (by nlinarith),?_,fun L hL => ?_⟩
  · by_cases hp : 0 < ∫ bp in priceSet n b r N.toNNReal l o, priceInt n b r N.toNNReal l o bp
    · obtain ⟨bp,hb,hpos⟩ : ∃ bp ∈ priceSet n b r N.toNNReal l o,
          0 < priceInt n b r N.toNNReal l o bp := by
        by_contra hc
        push Not at hc
        rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
          (hc x hx).antisymm priceInt_nonneg] at hp
        exact lt_irrefl _ hp
      obtain ⟨a,j,hread⟩ := price_read hb
      obtain ⟨s1,s2⟩ := price_slack hn hrh hR hGr hF hread hpos
      have m1 := le_max_left (mAVal n b N.toNNReal l) (mJVal n b N.toNNReal l + bp)
      have m2 := le_max_right (mAVal n b N.toNNReal l) (mJVal n b N.toNNReal l + bp)
      refine paths ⟨bp,hb⟩ ?_ ?_
      · rw [hread.first,cont_coe hn,mA_coe hn,← WithBot.coe_add,← WithBot.coe_add]
        exact WithBot.coe_le_coe.mpr (by linarith)
      · rw [hread.second,cont_coe hn,← single_mABot,mA_coe hn,single_mAVal,← WithBot.coe_add,
          ← WithBot.coe_add]
        exact WithBot.coe_le_coe.mpr (by linarith)
    · obtain ⟨z₀,hz₀,hA,hJ,-⟩ := meeting_cases
        (show 0 < meetCount n b N.toNNReal N l o by linarith)
      have hz2 : |(z₀:ℝ)| ≤ C*N+5 := by
        obtain ⟨b1,b2⟩ := abs_le.mp (show |(o.2:ℝ)| ≤ C*N by linarith)
        rcases hz₀ with rfl | rfl
        · exact hz1
        · push_cast; exact abs_le.mpr ⟨by linarith,by linarith⟩
      obtain ⟨g1,g2,g3⟩ := insert_price (z₀ := z₀) (ρ := R) hn hr0 hrh hq hR
        (fun c hc => (near (x' := z₀+c) hz2 (by rw [add_sub_cancel_left]; omega)).1) hA hJ
      have hs : ((1+R:ℝ):WithBot ℝ) ≤ ((5*R+5:ℝ):WithBot ℝ) :=
        WithBot.coe_le_coe.mpr (by linarith)
      exact paths g1 (g2.trans (add_le_add le_rfl hs)) (g3.trans (add_le_add le_rfl hs))
  · exact integral_congr_ae ((ae_restrict_iff'₀ (price_null hn)).mpr
      (.of_forall fun bp hb => capped_eq hn hrh hR hGr hF (by linarith) hb))

end TetrominoDeposition.Exchange.Weights
