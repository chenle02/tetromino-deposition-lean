/-
Le Chen. Proof of L:mix-a55, second part: on one sample the first piece
of a best path is replaced by a path from another start. The event that one start is behind
another by more than z is measurable and moves with the launches. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Control
public import TetrominoDeposition.Mix.Interior.Slide
import TetrominoDeposition.Shells.Diameter.SeeScore
import TetrominoDeposition.Shells.Diameter.SpliceJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Meet

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Shells.PanelShift
open Interior

universe v

/-- Some path from a start within W beats every path from another such start by more than z. -/
def Lag (t W z a : ℝ) (Y : AxisZ) : Prop :=
  ∃ p, slab a t Y p ∧ |(p.start : ℝ)| ≤ W ∧ ∃ x : ℤ, |(x : ℝ)| ≤ W ∧
    ∀ q, slab a t Y q → q.start = x → (q.reward : ℝ) + z < p.reward

section Move

variable {X Y : AxisZ} {a t r W z : ℝ}

lemma lag_sub (h : Follows a t r X Y) (hp : Lag t W z a X) : Lag t W z (a+r) Y := by
  obtain ⟨p, hp, hs, x, hx, hq⟩ := hp
  refine ⟨carry r p, carry_slab h hp, hs, x, hx, fun q hq' he => ?_⟩
  have h1 := carry_slab h.back hq'
  rw [add_neg_cancel_right] at h1
  have h2 := hq _ h1 he
  rw [carry_reward] at h2 ⊢
  exact h2

lemma lag_iff (h : Follows a t r X Y) : Lag t W z a X ↔ Lag t W z (a+r) Y := by
  refine ⟨lag_sub h, fun hp => ?_⟩
  have := lag_sub h.back hp
  rwa [add_neg_cancel_right] at this

lemma lag_reads (t W z a : ℝ) : ∃ E, Reads (Lag t W z a) E := by
  have H : Visible (id : AxisZ → AxisZ) (fun X => ∃ p : History,
      p.Across (id X) none (before a) (after (a+t)) ∧ (|(p.start : ℝ)| ≤ W ∧
        ∃ x : ℤ, |(x : ℝ)| ≤ W ∧ ¬ ∃ q : History,
          q.Across (id X) none (before a) (after (a+t)) ∧
            ¬ (q.start = x → (q.reward : ℝ) + z < p.reward))) := by
    refine Visible.path measurable_id fun p hp => (Visible.of_meas
      (hp.start (to_countable {i : ℤ | |(i : ℝ)| ≤ W}).measurableSet)).and (Visible.ex fun x =>
        (Visible.const _).and (Visible.neg (Visible.path measurable_id fun q hq => Visible.neg
          ((Visible.of_meas (measurableSet_eq_fun hq.start measurable_const)).imp
            (Visible.of_meas (measurableSet_lt (hq.reward.add measurable_const) hp.reward))))))
  refine H.congr fun X _ => exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun x => and_congr_right fun _ => ?_
  exact ⟨fun h q hq he => by_contra fun hn => h ⟨q, hq, fun hi => hn (hi he)⟩,
    fun h ⟨q, hq, hn⟩ => hn (h q hq)⟩

theorem lag_shift {S : Type v} [MeasurableSpace S] {Z : Diagram S} (D : FilmData Z)
    (t W z a : ℝ) :
    (Z.law.prod Z.law).real {ω | Lag t W z a (film Z ω)} =
      (Z.law.prod Z.law).real {ω | Lag t W z (-t) (film Z ω)} :=
  event_shift D (Lag t W z) (fun _ _ _ _ h => lag_iff h) a (lag_reads t W z (-t))

end Move

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {w : S × S}

/-- The replacement: the first piece of p, of length r, gives way to a path from x. -/
lemma swap (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2))
    (h0 : ∀ z, ¬ Launch (film X w) 0 z) {A : ℝ → ℝ} {T r s M K : ℝ} {p : History} {x : ℤ}
    (hr : 0 < r) (hsr : s ≤ r) (hrT : r ≤ T)
    (hq : ∀ z, ¬ Launch (film X w) (-((T - r) / X.α)) z)
    (hp : slab (-(T / X.α)) (T / X.α) (film X w) p)
    (hb : PiecesBounded X A 0 s M (Ioc 0 (X.physical T)) p.start p.finish p.reward w.2)
    (hj : ∀ j : ℤ, |(p.start : ℝ) - j| ≤ M * A r ^ 2 → Connects X (T - r) T x j K w.2) :
    ∃ q, slab (-(T / X.α)) (T / X.α) (film X w) q ∧ q.start = x ∧
      (p.reward : ℝ) ≤ q.reward + (K + M * A r) / X.d := by
  have hα : (0:ℝ) < X.α := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hr0 : 0 ≤ T - r := sub_nonneg.2 hrT
  have hlt : T - r < T := sub_lt_self _ hr
  have hT0 : 0 ≤ T := hr0.trans hlt.le
  have e : T - (T - r) = r := by ring
  have hpl := physical_lt X hr0 hlt
  obtain ⟨i, j, q₁, q₃, V₁, V₂, V₃, h1, h2, h3, hrew, hv⟩ :=
    slab_pieces hc hn hr0 hlt le_rfl h0 hq hp
  have hB : Between X (T - r) T (Ioc (X.physical (T - r)) (X.physical T)) :=
    ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
  obtain ⟨g1, g2⟩ := hb (T - r) T _ hr0 (by rwa [e]) hB (Ioc_subset_Ioc_left zero_le)
    _ _ _ _ _ _ _ _ h1 h2 h3 hrew
  rw [e] at g1 g2
  -- the layers
  have hfirst : p.first = before (-(T / X.α)) := hp.2.1
  have hlast : p.last = after 0 := by rw [hp.2.2, neg_add_cancel]
  have b1 : before (-(T / X.α)) ≤ before (-((T - r) / X.α)) :=
    before_le (neg_le_neg (div_le_div_of_nonneg_right hlt.le hα.le))
  have b2 := (splice_before_lt_after (-((T - r) / X.α))).le
  have b3 : after (-((T - r) / X.α)) ≤ after 0 :=
    after_le (neg_nonpos.2 (div_nonneg hr0 hα.le))
  have hon : p.On none (before (-((T - r) / X.α))) :=
    ⟨.inl rfl, hfirst.le.trans b1, (b2.trans b3).trans hlast.ge⟩
  -- the site where the new piece ends
  have hstart : p.start = p.site (before (-(T / X.α))) := by rw [splice_start hc hp.1, hfirst]
  have hnear : |(p.start : ℝ) - p.site (before (-((T - r) / X.α)))| ≤ M * A r ^ 2 := by
    have m1 := hv (before (-(T / X.α))) (.inl rfl) le_rfl (b1.trans b2)
    have m2 := hv (before (-((T - r) / X.α))) (.inl rfl) b1 b2
    rw [hstart]
    exact g1 _ m1 _ m2
  obtain ⟨n, V, hseg, hcost⟩ := hj _ hnear _ Ioo_subset_Ioc_self Ioc_subset_Icc_self
  obtain ⟨g, hg, hgs, hgf, hgr⟩ := line_history hn hpl.le ((piece_line hn).1 hseg)
  rw [physical_real X hT0, physical_real X hr0] at hg
  -- the rest of the old path
  have hrest := splice_outer hc hp (.inl rfl) (.inl rfl)
    (show p.Within (before (-((T - r) / X.α))) (before (-((T - r) / X.α))) from
      ⟨hon.2.1, le_rfl, hon.2.2⟩)
  obtain ⟨-, -, -, hR, hRs, -⟩ := hrest
  obtain ⟨hjoin, -⟩ := splice_two hc hg hR (hgf.trans hRs.symm)
  refine ⟨_, hjoin, hgs, ?_⟩
  have r1 := splice_reward_cut hc hp.1 hon
  have r2 := quiet_reward hc hp.1 (.inl rfl) hfirst.le b1 (b3.trans hlast.ge) hq
  rw [hfirst, ← r2] at r1
  rw [splice_join_reward, r1, hgr]
  have c1 := (abs_le.mp g2).1
  rw [e] at hcost
  unfold pathCost at c1
  push_cast
  rw [add_right_comm, add_le_add_iff_right, ← sub_le_iff_le_add', le_div_iff₀ hd]
  linarith

/-- Off the exceptions of the cost bounds, no start is behind another. -/
lemma not_lag (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2))
    (h0 : ∀ z, ¬ Launch (film X w) 0 z) {A : ℝ → ℝ} {T r s M K W R ρ E : ℝ}
    (hr : 0 < r) (hsr : s ≤ r) (hrT : r ≤ T) (hWR : W ≤ R) (hE : 0 ≤ E)
    (hq : ∀ z, ¬ Launch (film X w) (-((T - r) / X.α)) z)
    (hbest : BestExists X 0 (Ioc 0 (X.physical T)) 0 R ρ w.2)
    (hb : ∀ (x y q : ℤ) (V : Set ℤ), pieceOn X 0 (Ioc 0 (X.physical T)) x y q V w.2 →
      NearBest X 0 (Ioc 0 (X.physical T)) 0 R ρ E x y q w.2 →
        PiecesBounded X A 0 s M (Ioc 0 (X.physical T)) x y q w.2)
    (hj : ∀ i x j : ℤ, |(i : ℝ)| ≤ W → |(x : ℝ)| ≤ W → |(i : ℝ) - j| ≤ M * A r ^ 2 →
      Connects X (T - r) T x j K w.2) :
    ¬ Lag (T / X.α) W ((K + M * A r) / X.d) (-(T / X.α)) (film X w) := by
  rintro ⟨p, hp, hs, x, hx, hall⟩
  have hT : 0 < T := hr.trans_le hrT
  have hstart : |(p.start : ℝ) - 0| ≤ R := by rw [sub_zero]; exact hs.trans hWR
  obtain ⟨y, n, V, hV, hmax⟩ := hbest.1 p.start hstart
  obtain ⟨g, hg, hgs, hgf, hgr⟩ := piece_slab hn hT h0 hV
  have hpg : p.reward ≤ g.reward := by
    rw [hgr]
    exact hmax _ _ _ (slab_line hc hn hT.le h0 hp)
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hg' := hb _ _ _ _ (slab_line hc hn hT.le h0 hg) (.inl ⟨by rwa [hgs], fun y' q' V' h' => by
    rw [hgs] at h'
    rw [hgr]
    have := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 (hmax _ _ _ h')) hd.le
    linarith⟩)
  obtain ⟨q, h1, h2, h3⟩ := swap hc hn h0 hr hsr hrT hq hg hg' fun j =>
    hj _ x j (by rwa [hgs]) hx
  have h4 := hall q h1 h2
  have h5 : (p.reward : ℝ) ≤ g.reward := by exact_mod_cast hpg
  linarith

end OneSample

end TetrominoDeposition.Mix.Meet
