/-
Le Chen. L:mix-a52. On the event of L:mix-a44 every contender of the film
over the ages 0 to T has bounded range and cost on all intervals of length at least s.
-/
module

public import TetrominoDeposition.Mix.Spread.Film
public import TetrominoDeposition.Mix.Spread.Family
import TetrominoDeposition.Mix.Spread.Supply
import TetrominoDeposition.Ring.DyadicBox.Concatenate
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import TetrominoDeposition.Shells.Diameter.SpliceJoin
import TetrominoDeposition.Shells.Diameter.SpliceStay
import TetrominoDeposition.Shells.AxisShift.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.Spread

open Ages (Diagram)
open Cell (AxisZ)
open Cell.PhysicalScale (invScale)
open Shells Shells.Diameter Shells.PassageAgreement
open Shells.Variables (Scales cut_endpoints cut_cut)
open Shells.CuttingPlanarity (cutting site_initial)
open Graphical (Time Counts Route regular ring)
open Ring.Lift (seen visits)
open Ring.Box (segment route_visits)
open Repeated

universe v

section Layers

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {a c : Layer} {s T : Time} {p : History}

lemma site_seen (cs : List ℤ) (x : ℤ) (k : ℕ) : Cell.tracedSites cs x k ∈ seen x (visits x cs) := by
  induction cs generalizing x k with
  | nil => simp [Cell.tracedSites, seen]
  | cons e cs ih =>
    rw [visits, Ring.Lift.seen_cons]
    cases k with
    | zero => exact mem_insert _ _
    | succ k => exact mem_insert_of_mem _ (ih _ _)

/-- A path between two layers as a segment that visits all its sites. -/
lemma piece_sites (hn : regular n) (hp : p.Across (axis n b u) none a c)
    (hc : c = pre s ∨ c = post s) : ∃ V, segment n b s (span a c) p.start p.finish p.reward V ∧
      ∀ d, p.site d ∈ V := by
  obtain ⟨z, q₁, q₂, c₁, c₂, g₁, g₂, gw, gr⟩ := steps_of_path hn hp hc
  refine ⟨_, ⟨z, q₁, q₂, _, _, ⟨c₁, g₁, rfl⟩, ⟨c₂, g₂, rfl⟩, gr, rfl⟩, fun d => ?_⟩
  rw [← (route_visits g₁).2 c₂, ← gw]
  exact site_seen _ _ _

/-- Without a launch at the time r a path can end after it. -/
lemma extend_after {Y : AxisZ} (hY : RegularAxis Y) {r : ℝ} (hq : ∀ z, ¬ Launch Y r z)
    (hp : p.Across Y none a (before r)) : ∃ p' : History, p'.Across Y none a (after r) ∧
      p'.start = p.start ∧ p'.finish = p.finish ∧ p'.reward = p.reward := by
  have hc := (cuttingPlanarity Y hY).1
  obtain ⟨p₀, ⟨h0, h1, h2⟩, -⟩ := Shells.Variables.stay hY (.inl rfl) (.inr (.inl rfl))
    (splice_before_lt_after r).le p.finish 0
  have k := splice_quiet hq h0
  obtain ⟨e1, e2⟩ := splice_two hc hp h0 h1.symm
  exact ⟨p.join p₀, e1, rfl, e2.trans h2, by rw [splice_join_reward, k.2, add_zero]⟩

/-- A segment over the ages 0 to T is a path of the film. -/
lemma path_of_piece (hX : RegularAxis (axis n b u)) (hn : regular n) {x y q : ℤ} {V : Set ℤ}
    (h : segment n b 0 (span (pre T) (post 0)) x y q V) :
    ∃ p : History, p.Across (axis n b u) none (pre T) (post 0) ∧ p.start = x ∧ p.finish = y ∧
      p.reward = q := by
  obtain ⟨z, q₁, q₂, U, W, h₁, h₂, rfl, -⟩ := h
  have no : ∀ t ∈ span (pre T) (post 0) ∩ {(0:Time)}, ¬ ring n z t := by
    rintro t ⟨-, rfl⟩ h
    exact lt_irrefl _ h.1
  obtain ⟨rfl, rfl, -⟩ := (Ring.Confined.route_empty no).1 h₂
  obtain ⟨cs, hr, -⟩ := h₁
  rw [span_post] at hr
  obtain ⟨ds, hv, -, hf, he⟩ := of_route hn u (pre_layer _) (pre_le_pre.2 zero_le) hr
  have quiet : ∀ z, ¬ Launch (axis n b u) (-((0:Time):ℝ)) z := by
    rw [NNReal.coe_zero, neg_zero]
    exact AxisShift.no_zero _
  obtain ⟨p', h1, h2, h3, h4⟩ :=
    extend_after hX quiet (p := path (pre T) 0 x ds) (a := pre T) ⟨hv, rfl, rfl⟩
  exact ⟨p', h1, h2, h3.trans hf, by rw [h4, he, add_zero]⟩

/-- The three pieces of a path cut at two layers, over the parts of its set of times. -/
lemma three_pieces (hn : regular n) {e : Layer} {R F' R' : Time}
    (hp : p.Across (axis n b u) none (pre T) e) (he : e = pre R ∨ e = post R)
    (oa : p.On none a) (oc : p.On none c) (hac : a < c)
    (ha : a = pre F' ∨ a = post F') (hc : c = pre R' ∨ c = post R') :
    ∃ V₁ V₂ V₃, segment n b F' ((span (pre T) e ∩ Ici F') \ span a c) p.start (p.site a)
        (p.restrict (pre T) a).reward V₁ ∧
      segment n b R' (span a c) (p.site a) (p.site c) (p.restrict a c).reward V₂ ∧
      segment n b R ((span (pre T) e ∩ Iic R') \ span a c) (p.site c) p.finish
        (p.restrict c e).reward V₃ ∧
      p.reward = (p.restrict (pre T) a).reward + (p.restrict a c).reward +
        (p.restrict c e).reward ∧
      ∀ d ∈ Icc a c, p.site d ∈ V₂ := by
  have hcut := cutting (axis n b u)
  have le : IsLayer none e := hp.2.2 ▸ hp.1.2.1
  have h₁ : pre T ≤ a := hp.2.1.symm.trans_le oa.2.1
  have h₂ : c ≤ e := oc.2.2.trans_eq hp.2.2
  have o₁ : p.On none (pre T) := ⟨pre_layer T, hp.2.1.le, oa.2.2.trans' h₁⟩
  have o₂ : p.On none e := ⟨le, oc.2.1.trans h₂, hp.2.2.ge⟩
  have e₁ : p.site (pre T) = p.start := by rw [← hp.2.1]; exact site_initial hp.1
  have e₂ : p.site e = p.finish := by rw [← hp.2.2]; rfl
  have a₁ : pre F' ≤ a ∧ a ≤ post F' := by
    rcases ha with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  have b₁ : pre R' ≤ c ∧ c ≤ post R' := by
    rcases hc with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  have k₁ := cut_endpoints hcut hp.1 o₁ oa h₁
  have k₂ := cut_endpoints hcut hp.1 oa oc hac.le
  have k₃ := cut_endpoints hcut hp.1 oc o₂ h₂
  obtain ⟨V₁, s₁, -⟩ := piece_sites hn k₁.1 ha
  obtain ⟨V₂, s₂, t₂⟩ := piece_sites hn k₂.1 hc
  obtain ⟨V₃, s₃, -⟩ := piece_sites hn k₃.1 he
  rw [k₁.2.1, k₁.2.2, e₁] at s₁
  rw [k₂.2.1, k₂.2.2] at s₂
  rw [k₃.2.1, k₃.2.2, e₂] at s₃
  have m₁ : (span (pre T) e ∩ Ici F') \ span a c = span (pre T) a := by
    ext t
    constructor
    · rintro ⟨⟨g₁, g₂⟩, g₃⟩
      refine ⟨g₁.1, (pre_or_post oa.1 t).resolve_left fun g₄ => ?_⟩
      have g₅ := (pre_or_post oc.1 t).resolve_right fun g => g₃ ⟨g₄, g⟩
      exact ((a₁.1.trans_lt hac).trans_le (g₅.trans (pre_le_pre.2 g₂))).false
    · rintro ⟨g₁, g₂⟩
      exact ⟨⟨⟨g₁, g₂.trans (hac.le.trans h₂)⟩, post_le_post.1 (g₂.trans a₁.2)⟩,
        fun g => not_both g.1 g₂⟩
  have m₂ : (span (pre T) e ∩ Iic R') \ span a c = span c e := by
    ext t
    constructor
    · rintro ⟨⟨g₁, g₂⟩, g₃⟩
      refine ⟨(pre_or_post oc.1 t).resolve_right fun g₄ => ?_, g₁.2⟩
      have g₅ := (pre_or_post oa.1 t).resolve_left fun g => g₃ ⟨g, g₄⟩
      exact ((g₅.trans_lt hac).trans_le (b₁.2.trans (post_le_post.2 g₂))).false
    · rintro ⟨g₁, g₂⟩
      exact ⟨⟨⟨(h₁.trans hac.le).trans g₁, g₂⟩, pre_le_pre.1 (b₁.1.trans g₁)⟩,
        fun g => not_both g₁ g.2⟩
  refine ⟨V₁, V₂, V₃, m₁ ▸ s₁, s₂, m₂ ▸ s₃, ?_, fun d hd => ?_⟩
  · have r₁ := splice_reward_cut hcut hp.1 oa
    have k₄ := cut_endpoints hcut hp.1 oa o₂ (hac.le.trans h₂)
    have r₂ := splice_reward_cut hcut k₄.1.1 (a := c) ⟨oc.1, hac.le, h₂⟩
    change (p.restrict a e).reward = ((p.restrict a e).restrict a c).reward +
      ((p.restrict a e).restrict c e).reward at r₂
    rw [hp.2.1, hp.2.2] at r₁
    rw [cut_cut hcut hp.1 oa o₂ le_rfl hac.le h₂, cut_cut hcut hp.1 oa o₂ hac.le h₂ le_rfl] at r₂
    rw [r₁, r₂, add_assoc]
  · have := t₂ d
    rwa [Shells.Variables.cut_site hcut hp.1 oa oc hd] at this

end Layers

section Contenders

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {w : S × S} {A : ℝ → ℝ}
  {t₀ T s D H β : ℝ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ} {p : History}

lemma time_span (hT : 0 ≤ T) :
    before (-(T / X.α)) = pre (X.physical T) ∧ after (-(T / X.α) + T / X.α) = post 0 := by
  constructor
  · rw [pre, physical_coe hT]
  · rw [post, neg_add_cancel, NNReal.coe_zero, neg_zero]

/-- A contender is a near maximizer in one of the three senses of L:mix-a44. -/
lemma near_of_contender (hX : RegularAxis (film X w)) (hn : regular (X.N w.2)) (hT : 0 ≤ T)
    (hH : 1 ≤ H) (hD : 2 * H ≤ D) (hfit : l.fits (D * A T ^ 2) (H * A T ^ 2)) (hs : 0 ≤ A s)
    (hp : Contender (slab (-(T / X.α)) (T / X.α) (film X w)) (l.price r) (A s / X.d) p) :
    NearBest X 0 (span (pre (X.physical T)) (post 0)) 0 (D * A T ^ 2) (2 * H * A T ^ 2)
      (2 * H * A s) p.start p.finish p.reward w.2 := by
  have hd := d_pos X
  have e₀ : X.physical 0 = 0 := by simp [Diagram.physical]
  obtain ⟨x, ⟨M, y, hM, ⟨hq, f, hf, rfl⟩, rfl⟩, hx⟩ := hp
  -- a competitor with the same offer
  have rival {x' y' q' : ℤ} {V : Set ℤ}
      (h : pieceOn X 0 (span (pre (X.physical T)) (post 0)) x' y' q' V w.2)
      (hf' : l.price r x' y' f) : X.d * q' ≤ X.d * p.reward + 2 * H * A s := by
    rw [pieceOn, e₀] at h
    obtain ⟨p', h1, h2, h3, h4⟩ := path_of_piece (u := Cell.stored X.N X.B w.1) hX hn h
    have h5 : slab (-(T / X.α)) (T / X.α) (film X w) p' := by
      rw [slab, (time_span (X := X) hT).1, (time_span (X := X) hT).2]
      exact h1
    have h6 : f + p'.reward ≤ M :=
      (maximum_iff.mp hM).2 p' _ ⟨h5, f, by rw [h2, h3]; exact hf', rfl⟩
    rw [h4] at h6
    have h7 : (q':ℝ) ≤ p.reward + A s / X.d := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hd.le
    rw [mul_add, mul_div_cancel₀ _ hd.ne'] at h8
    nlinarith
  cases l with
  | free site =>
    obtain ⟨r1, r2, ⟨k, hk, hr⟩, h2, h3⟩ := hf
    refine .inl ⟨?_, fun y' q' V h => rival h ⟨r1, r2, ⟨k, hk, hr⟩, h2, h3⟩⟩
    rw [sub_zero, ← hk]
    exact hfit k
  | pairs ends =>
    obtain ⟨k, hk, hr⟩ := hf
    obtain ⟨g1, g2⟩ := hfit k
    rw [hk] at g1 g2
    have hA := sq_nonneg (A T)
    refine .inr (.inr ⟨?_, ?_, fun q' V h => rival h ⟨k, hk, hr⟩⟩)
    · rw [sub_zero, sub_zero]
      refine (min_le_left _ _).trans (g1.trans (mul_le_mul_of_nonneg_right ?_ hA))
      linarith
    · refine (abs_sub _ _).trans ?_
      linarith

/-- **Control of one contender.** -/
lemma control_one {σ : Spans} {k n : ℕ} {Q U L : ℝ} (hX : RegularAxis (film X w))
    (hn : regular (X.N w.2)) (hH : 1 ≤ H) (hD : 2 * H ≤ D) (hs₀ : 0 < s) (hst : t₀ ≤ s)
    (hsT : s ≤ T) (hfit : l.fits (D * A T ^ 2) (H * A T ^ 2)) (hA : ∀ h, 0 < h → 0 ≤ A h)
    (hW : ∀ h, σ.W h = A (X.α * h) ^ 2) (hB : ∀ h, σ.B h = A (X.α * h) / X.d)
    (hsize : Q * (U + Real.log (2 + T / s) + Real.log (2 + D)) ^ n ≤ s)
    (hL : Q * (U + Real.log (2 + T / s) + Real.log (2 + D)) ^ k ≤ L)
    (hω : w.2 ∈ ordinaryHold X A t₀ (2 * H) Q k n 0 T U 0)
    (hp : Contender (slab (-(T / X.α)) (T / X.α) (film X w)) (l.price r) (A s / X.d) p) :
    RangeCost σ (launchSpeed X) (s / X.α) L p := by
  have hα := X.pos
  have hd := d_pos X
  have hT : 0 ≤ T := hs₀.le.trans hsT
  have e₀ : X.physical 0 = 0 := by simp [Diagram.physical]
  have hq : p.Across (film X w) none (pre (X.physical T)) (post 0) := by
    obtain ⟨x, ⟨M, y, hM, ⟨hq, -⟩, -⟩, -⟩ := hp
    rw [slab, (time_span (X := X) hT).1, (time_span (X := X) hT).2] at hq
    exact hq
  have near := near_of_contender hX hn hT hH hD hfit (hA s hs₀) hp
  have btw : Between X 0 T (span (pre (X.physical T)) (post 0)) := by
    rw [Between, e₀]
    exact ⟨fun t ht => ⟨pre_le_pre.2 ht.2.le, post_le_post.2 ht.1.le⟩,
      fun t ht => ⟨post_le_post.1 ht.2, pre_le_pre.1 ht.1⟩⟩
  obtain ⟨V, hV, -⟩ := piece_sites (u := Cell.stored X.N X.B w.1) hn hq (.inr rfl)
  have hV' : pieceOn X 0 (span (pre (X.physical T)) (post 0)) p.start p.finish p.reward V w.2 := by
    rw [pieceOn, e₀]
    exact hV
  have key := (hω D s (by linarith) hst hsize 0 T le_rfl (by linarith) (by linarith) _ btw).2
    p.start p.finish p.reward V hV' (by rwa [sub_zero])
  intro a c oa oc hac h hh
  have hsα : 0 < s / X.α := div_pos hs₀ hα
  have hlt : a < c := lt_of_le_of_ne hac fun e => by
    have : h = 0 := by simp only [h, e, sub_self]
    linarith
  have tm : ∀ {c d : Layer}, c ≤ d → time c ≤ time d := fun h => Shells.Repeat.time_mono h
  have t₁ : time c ≤ 0 := by
    have := tm (oc.2.2.trans_eq hq.2.2)
    rwa [show time (post 0) = 0 by simp [time, post, after]] at this
  have t₂ : -(X.physical T : ℝ) ≤ time a := tm (hq.2.1.symm.trans_le oa.2.1)
  have t₃ : time a ≤ time c := tm hac
  obtain ⟨F', hF'⟩ : ∃ F' : Time, (F' : ℝ) = -time a := ⟨⟨-time a, by linarith⟩, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : Time, (R' : ℝ) = -time c := ⟨⟨-time c, by linarith⟩, rfl⟩
  have ha := layer_at (s := F') oa.1 (by rw [hF', neg_neg])
  have hc := layer_at (s := R') oc.1 (by rw [hR', neg_neg])
  obtain ⟨V₁, V₂, V₃, s₁, s₂, s₃, hrew, hsite⟩ :=
    three_pieces (u := Cell.stored X.N X.B w.1) hn hq (.inr rfl) oa oc hlt ha hc
  have eF : X.physical (X.α * F') = F' := physical_back F'
  have eR : X.physical (X.α * R') = R' := physical_back R'
  have hhF : (X.α : ℝ) * F' - X.α * R' = X.α * h := by rw [hF', hR']; simp only [h]; ring
  have hh' : s ≤ X.α * h := (div_le_iff₀' hα).1 hh
  have a₁ : pre F' ≤ a ∧ a ≤ post F' := by
    rcases ha with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  have b₁ : pre R' ≤ c ∧ c ≤ post R' := by
    rcases hc with e | e <;> rw [e]
    exacts [⟨le_rfl, (pre_lt_post _).le⟩, ⟨(pre_lt_post _).le, le_rfl⟩]
  have hb : Between X (X.α * R') (X.α * F') (span a c) := by
    rw [Between, eF, eR]
    exact ⟨fun t ht => ⟨a₁.2.trans (post_le_pre.2 ht.2), (post_le_pre.2 ht.1).trans b₁.1⟩,
      fun t ht => ⟨post_le_post.1 (ht.2.trans b₁.2), pre_le_pre.1 (a₁.1.trans ht.1)⟩⟩
  have hsub : span a c ⊆ span (pre (X.physical T)) (post 0) := fun t ht =>
    ⟨(hq.2.1.symm.trans_le oa.2.1).trans ht.1, ht.2.trans (oc.2.2.trans_eq hq.2.2)⟩
  obtain ⟨g1, g2⟩ := key (X.α * R') (X.α * F') (span a c) (mul_nonneg hα.le R'.2) (by rwa [hhF])
    hb hsub (p.site a) (p.site c) _ _ _ V₁ V₂ V₃ (by rw [pieceOn, eF]; exact s₁)
    (by rw [pieceOn, eR]; exact s₂) (by rw [pieceOn, eR, e₀]; exact s₃) hrew
  rw [hhF] at g1 g2
  have hA' := hA (X.α * h) (hs₀.trans_le hh')
  constructor
  · have hcost : X.d * (p.restrict a c).cost (launchSpeed X) =
        pathCost X (X.α * h) (p.restrict a c).reward := by
      rw [History.cost, ← cost_scale, mul_div_cancel_left₀ _ hα.ne']
      rfl
    rw [← hcost, abs_mul, abs_of_pos hd] at g2
    rw [hB]
    refine le_of_mul_le_mul_left (g2.trans ((mul_le_mul_of_nonneg_right hL hA').trans_eq ?_)) hd
    field_simp
  · intro e f oe of he hf
    rw [hW]
    exact (g1 _ (hsite e he) _ (hsite f hf)).trans
      (mul_le_mul_of_nonneg_right hL (sq_nonneg _))

end Contenders

end TetrominoDeposition.Mix.Spread
