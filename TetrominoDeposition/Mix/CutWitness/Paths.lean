/-
Le Chen. L:mix-witness, second part. Off the two exceptional events the
paths of the old proof exist at every cut with weight. The gradients (L:mix-a15) are a
hypothesis. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutWitness.Price
public import TetrominoDeposition.Mix.CutWitness.Sizes
public import TetrominoDeposition.Mix.CutWitness.Threshold
public import TetrominoDeposition.Exchange.WitnessClosure
public import TetrominoDeposition.Exchange.PriceIdentity.ScoreBridge

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Topology

namespace TetrominoDeposition.Mix.CutWitness

open Ages (Diagram)
open Exchange Exchange.Weights Shells PriceSample
open Graphical (Counts Time)

section Pathwise

variable {n : Counts} {b : Cell.Bits} {N s s' cell ellS ellX : ℝ} {l : Ordered.Offers} {o : Cut}

/-- Larger slacks. -/
lemma paths_mono (h : PathsAt n b N l o s) (hs : s ≤ s') : PathsAt n b N l o s' := by
  have hc : (s : WithBot ℝ) ≤ (s' : WithBot ℝ) := WithBot.coe_le_coe.mpr hs
  obtain ⟨h1,h2,h3,k,p,q,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := h
  exact ⟨h1,h2.trans (add_le_add le_rfl hc),h3.trans (add_le_add le_rfl hc),
    k,p,q,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12.trans hs,a13.trans hs⟩

/-- Paths at a cut are counted at a rational cut shortly before, in the same cell. -/
lemma counted_cell (h : PathsAt n b N l o s) (h1 : o.1 < N) (hc : 0 < cell) {i : ℤ}
    (hi0 : 0 ≤ i) (hi : cell * i < o.1) (hi' : o.1 < cell * (i + 1)) (hs : s ≤ ellS)
    (hx : 1 ≤ ellX) : countedAtP n b N.toNNReal N ellS ellX cell l i o.2 := by
  obtain ⟨-,-,-,k,p,q,a1,a2,a3,a4,a5,a6,a7,-,-,-,-,a12,a13⟩ := h
  obtain ⟨u,hu,hU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((site_left a1.1 (-(N-o.1))).and (site_left a2.1 (-(N-o.1))))
  have hu' : u < -(N-o.1) := hu
  obtain ⟨t,t1,t2⟩ := exists_rat_btwn (show max (cell * i) (u+N) < o.1 from
    max_lt hi (by linarith))
  obtain ⟨t3,t4⟩ := max_lt_iff.mp t1
  have hf : 0 ≤ cell * i := mul_nonneg hc.le (by exact_mod_cast hi0)
  obtain ⟨e1,e2⟩ := hU (show -(N-(t:ℝ)) ∈ Ioo u (-(N-o.1)) from ⟨by linarith,by linarith⟩)
  have hl1 : Shells.before (-N) ≤ Shells.before (-(N-(t:ℝ))) := layer_mono (by linarith)
  have hl2 : Shells.before (-(N-(t:ℝ))) ≤ Shells.before (-(N-o.1)) := layer_mono (by linarith)
  have hl3 : Shells.before (-(N-o.1)) ≤ Shells.before (0:ℝ) := layer_mono (by linarith)
  refine ⟨t,t3.le,t2.trans hi',by linarith,by linarith,k,p,q,o.2+1,
    a1,a2,a3,a4,e1.trans a5,e2.trans a6,?_,?_,a12.trans hs,a13.trans hs⟩
  · have : |(o.2:ℝ)-((o.2+1:ℤ):ℝ)| = 1 := by push_cast; norm_num
    rw [this]; exact hx
  · -- a meeting of the shorter prefixes is a meeting of the longer ones
    have part {g : History} (hg : g.Across (pastAxis n b) none
        (Shells.before (-N)) (Shells.before (0:ℝ))) {m : Layer} (hm : IsLayer none m)
        (m1 : Shells.before (-N) ≤ m) (m2 : m ≤ Shells.before (0:ℝ)) :
        (g.restrict (Shells.before (-N)) m).Across (pastAxis n b) none (Shells.before (-N)) m ∧
          ∀ c ∈ Icc (Shells.before (-N)) m,
            (g.restrict (Shells.before (-N)) m).site c = g.site c := by
      obtain ⟨hv,hf',hl'⟩ := hg
      exact (CuttingPlanarity.cutting (pastAxis n b)).1 g none hv _ _ (.inl rfl) hm
        ⟨hf'.le,m1,m2.trans hl'.ge⟩
    obtain ⟨p1,p2⟩ := part a1 (.inl rfl) hl1 (hl2.trans hl3)
    obtain ⟨q1,q2⟩ := part a2 (.inl rfl) hl1 (hl2.trans hl3)
    obtain ⟨p3,p4⟩ := part a1 (.inl rfl) (hl1.trans hl2) hl3
    obtain ⟨q3,q4⟩ := part a2 (.inl rfl) (hl1.trans hl2) hl3
    rintro c ⟨⟨c0,c1,c2⟩,-,c5⟩
    have hc : c ∈ Icc (Shells.before (-N)) (Shells.before (-(N-(t:ℝ)))) :=
      ⟨p1.2.1.symm.le.trans c1,c2.trans p1.2.2.le⟩
    have hc' : c ∈ Icc (Shells.before (-N)) (Shells.before (-(N-o.1))) := ⟨hc.1,hc.2.trans hl2⟩
    refine a7 c ⟨⟨c0,p3.2.1.le.trans hc'.1,hc'.2.trans p3.2.2.ge⟩,
      ⟨c0,q3.2.1.le.trans hc'.1,hc'.2.trans q3.2.2.ge⟩,?_⟩
    exact (p4 c hc').trans ((p2 c hc).symm.trans (c5.trans ((q2 c hc).trans (q4 c hc').symm)))

end Pathwise

/-- Almost every cut is not at the end of a cell. -/
lemma cell_ae {α : ℝ} (hα : 0 < α) (N : ℝ) : ∀ᵐ o ∂cuts α N, (⌊α * o.1⌋ : ℝ) < α * o.1 := by
  have hc : (range fun z : ℤ => (z:ℝ) / α).Countable := countable_range _
  have h1 : ∀ᵐ t ∂(ENNReal.ofReal α • volume.restrict (Ioo 0 N) : Measure ℝ),
      (⌊α * t⌋ : ℝ) < α * t := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_of_ae (hc.ae_notMem volume)] with t ht
    refine (Int.floor_le _).lt_of_ne fun e => ht ⟨⌊α * t⌋,?_⟩
    change (⌊α * t⌋ : ℝ) / α = t
    rw [e,mul_div_cancel_left₀ _ hα.ne']
  exact Measure.quasiMeasurePreserving_fst.ae h1

variable {S : Type*} [MeasurableSpace S]

/-- The free continuation of the price sample is the flat score, in sticky units. -/
lemma score_cont (X : Diagram S) {ω : S} (hn : Graphical.good (X.N ω)) (s : ℝ) (x : ℤ) :
    X.score 0 s 0 x ω = X.d * cont (X.N ω) (X.B ω) (X.physical s) x - X.drift * s := by
  have e : hMax (X.N ω) (X.B ω) (X.physical s) x = _ := PriceIdentity.sMax_eq_lineScore_coe hn x
  have hs : X.slab 0 s = Cell.initialWindow (X.physical s) := by
    apply Subtype.ext
    simp [Diagram.slab,Diagram.physical,Cell.moveWindow,Cell.initialWindow]
  unfold cont
  rw [e]
  simp [Diagram.score,hs]

/-- What the gradients give at a sticky age: the sticky differences at every cut. -/
lemma cont_close (X : Diagram S) {ω : S} (hn : Graphical.good (X.N ω)) {T R : ℝ}
    (h : ∀ s ∈ Icc 0 T, ∀ x x' : ℤ, |(x : ℝ)| ≤ 32 * T + 5 → |x' - x| ≤ 3 →
      |X.score 0 s 0 x' ω - X.score 0 s 0 x ω| ≤ R) {N t : ℝ} (hN : X.α * N = T)
    (h0 : 0 < t) (h1 : t < N) {x x' : ℤ} (hx : |(x : ℝ)| ≤ 32 * T + 5) (hxx : |x' - x| ≤ 3) :
    X.d * |cont (X.N ω) (X.B ω) (N - t).toNNReal x' - cont (X.N ω) (X.B ω) (N - t).toNNReal x|
      ≤ R := by
  have hα := X.pos
  have e : X.physical (X.α * (N - t)) = (N - t).toNNReal := by
    rw [Diagram.physical,mul_div_cancel_left₀ _ hα.ne']
  have h2 := h (X.α * (N - t)) ⟨mul_nonneg hα.le (by linarith),by nlinarith⟩ x x' hx hxx
  rw [score_cont X hn,score_cont X hn,e] at h2
  have e' (a b c : ℝ) : X.d * |a - b| = |X.d * a - c - (X.d * b - c)| := by
    rw [show X.d * a - c - (X.d * b - c) = X.d * (a - b) by ring,abs_mul,abs_of_pos (root_pos X)]
  exact (e' _ _ _).trans_le h2

/-- L:mix-witness at one configuration off the exceptional events. -/
lemma witness_at (X : Diagram S) {hor : ℕ → ℝ} {good : Set S} (hG : GoodSetP X.law X.N X.B hor good)
    {ω : S} (hω : ω ∈ good) {n : ℕ} {l : Ordered.Offers} {T R : ℝ} (hT : X.α * hor n = T)
    (hT0 : 0 < T) (hR : 0 ≤ R)
    (hr : reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l ≤ 31 * T)
    (hg : ∀ s ∈ Icc 0 T, ∀ x x' : ℤ, |(x : ℝ)| ≤ 32 * T + 5 → |x' - x| ≤ 3 →
      |X.score 0 s 0 x' ω - X.score 0 s 0 x ω| ≤ R) :
    ∀ᵐ o ∂(stickyFamily X hor good).ν n, 0 < ((stickyFamily X hor good).sample n l).weight o ω →
      X.α * ((stickyFamily X hor good).sample n l).price o ω ≤ 16 * (2 + R) ^ 2 ∧
      (∀ D : ℝ, 5 * R + 5 ≤ Real.log (2 + T) ^ D →
        ((⌊X.α * o.1⌋,o.2),ω) ∈ ((stickyFamily X hor good).sample n l).counted D) ∧
      (∀ L : ℝ, 5 * R + 5 ≤ L → ((stickyFamily X hor good).sample n l).capped (L / X.d) o ω =
        ((stickyFamily X hor good).sample n l).price o ω) ∧
      PathsAt (X.N ω) (X.B ω) (hor n) l o ((5 * R + 5) / X.d) := by
  have hn := hG.2.2.1 ω hω
  have hα := X.pos
  have hd := root_pos X
  have hd1 := root_le_one X
  have e : T / X.α = hor n := by rw [← hT,mul_div_cancel_left₀ _ hα.ne']
  have eN : X.physical T = (hor n).toNNReal := by rw [Diagram.physical,e]
  rw [e,eN] at hr
  have grad : GradientsAt (X.N ω) (X.B ω) (hor n) (32 * X.α) (R / X.d) := by
    intro t h0 h1 x x' hx hxx
    have hx' : |(x : ℝ)| ≤ 32 * T + 5 := by rw [← hT]; linarith
    have h2 : |cont (X.N ω) (X.B ω) (hor n - t).toNNReal x' -
        cont (X.N ω) (X.B ω) (hor n - t).toNNReal x| ≤ R / X.d := by
      rw [le_div_iff₀ hd,mul_comm]
      exact cont_close X hn hg hT h0 h1 hx' hxx
    obtain ⟨h3,h4⟩ := abs_le.mp h2
    dsimp only
    rw [cont_coe hn,cont_coe hn,← WithBot.coe_add,← WithBot.coe_add]
    exact ⟨WithBot.coe_le_coe.mpr (by linarith),WithBot.coe_le_coe.mpr (by linarith)⟩
  have slack : 5 * (R / X.d) + 5 ≤ (5 * R + 5) / X.d := by
    rw [le_div_iff₀ hd,add_mul,mul_assoc,div_mul_cancel₀ _ hd.ne']
    linarith
  filter_upwards [cut_ae hn X.α (hor n),cell_ae hα (hor n)] with o ho hf
  obtain ⟨h0,h1,h2⟩ := ho
  simp only [stickyFamily,priceFamilyP,Sample.weight,ite_eq_left hω]
  intro h
  obtain ⟨-,p2,p3⟩ := cut_paths hn h0 h1 h2 (div_nonneg hR hd.le) grad
    (hr.trans (by rw [← hT]; nlinarith)) h
  have hz := (cap_at hn h0 h1 h2 h).2
  have p4 := paths_mono p2 slack
  refine ⟨(price_cut X hn _ _ l o).trans ?_,fun D hD => ⟨hω,?_⟩,
    fun L hL => p3 _ (slack.trans (div_le_div_of_nonneg_right hL hd.le)),p4⟩
  · have hP : cutRange X ω (hor n - o.1).toNNReal o.2 ≤ 2 + R := by
      unfold cutRange
      refine add_le_add (by linarith) (Finset.sup'_le _ _ fun y hy => ?_)
      rw [Finset.mem_Icc] at hy
      exact cont_close X hn hg hT h0 h1 (by linarith) (abs_le.mpr ⟨by omega,by omega⟩)
    have := cutRange_pos X ω (hor n - o.1).toNNReal o.2
    gcongr
  · have hi (i : ℝ) : (X.α : ℝ)⁻¹ * i < o.1 ↔ i < X.α * o.1 := by
      rw [inv_mul_lt_iff₀ hα]
    have hi' (i : ℝ) : o.1 < (X.α : ℝ)⁻¹ * i ↔ X.α * o.1 < i := by
      rw [lt_inv_mul_iff₀ hα]
    refine counted_cell p4 h1 (inv_pos.mpr hα) (Int.floor_nonneg.mpr (by positivity))
      ((hi _).mpr hf) ((hi' _).mpr (Int.lt_floor_add_one _)) ?_ ?_
    · unfold stickySlack
      rw [hT]
      exact div_le_div_of_nonneg_right hD hd.le
    · unfold stickySites
      rw [hT]
      linarith

/-- L:mix-witness, second part, from the gradients. -/
theorem cutWitness.{v} (H : CutGradients.{v}) : CutWitness.{v} := by
  obtain ⟨C,c,hC,hc,H⟩ := H
  intro C₀ J hC₀ hJ
  obtain ⟨n₀,h1,h⟩ := threshold hC hc hC₀ hJ
  refine ⟨n₀,h1,fun S _ X hor good hG n hn hT hT' l hl => ?_⟩
  obtain ⟨w16,w90,l4,l1,err⟩ := h n hn _ hT hT'
  set T := X.α * hor n with hTd
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h1.trans hn
  have T1 : 1 ≤ T := n1.trans hT
  have e₁ := cutSizes S X T 0 (by linarith) le_rfl (by linarith) l hl
  have e₂ := H S X T 32 (scaleW n) (by linarith) (by norm_num) w16
  simp only [add_zero] at e₁
  refine le_trans ?_ ((add_le_add e₁ e₂).trans err)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (measureReal_union_le _ _)
  filter_upwards [hG.2.1] with ω hω bad
  by_contra ok
  rw [mem_union,not_or] at ok
  obtain ⟨g₁,g₂⟩ := ok
  refine bad ?_
  filter_upwards [witness_at X hG hω (l := l) hTd.symm (by linarith)
    (show 0 ≤ Real.log (2 + n) ^ 3 by positivity) (not_not.mp g₁).1
    fun s hs x x' hx hxx => (not_not.mp g₂ s hs x x' hx hxx).trans w90] with o ho hw
  obtain ⟨p1,p2,p3,p4⟩ := ho hw
  refine ⟨p1,fun D hD => p2 D (l4.trans ?_),p3,p4⟩
  have up : Real.log (2 + n) ≤ Real.log (2 + T) := Real.log_le_log (by linarith) (by linarith)
  calc Real.log (2 + n) ^ 4 = Real.log (2 + n) ^ (4 : ℝ) := by norm_cast
    _ ≤ Real.log (2 + n) ^ D := Real.rpow_le_rpow_of_exponent_le l1 hD
    _ ≤ _ := Real.rpow_le_rpow (by linarith) up (by linarith)

end TetrominoDeposition.Mix.CutWitness
