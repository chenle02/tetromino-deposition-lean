/-
Le Chen. Proof: a path of the film over a piece of the window (-T, 0),
cut at a quiet time, and the exits from the cylinder on one sample. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Pieces
public import TetrominoDeposition.Mix.Interior.Leg
public import TetrominoDeposition.Shells.Interior.ExitPiece
public import TetrominoDeposition.Mix.PathCostTarget
import TetrominoDeposition.Shells.CuttingPlanarity.Single
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Shells.Diameter.SpliceStay
import TetrominoDeposition.Shells.Interior.ExitSite
import TetrominoDeposition.Shells.Interior.TwinBest
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Graphical (Time)
open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Shells.Interior (ExitPiece exit_site shut shut_panel)

section Quiet

variable {Y : AxisZ} {p : History}

lemma list_below (F : List ℝ) {u x : ℝ} (h : u < x) :
    ∃ u', u ≤ u' ∧ u' < x ∧ ∀ s ∈ F, u' < s → x ≤ s := by
  induction F with
  | nil => exact ⟨u, le_rfl, h, by simp⟩
  | cons s F ih =>
    obtain ⟨u', h1, h2, h3⟩ := ih
    by_cases hs : s < x
    · refine ⟨max u' s, h1.trans (le_max_left _ _), max_lt h2 hs, fun z hz hu => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd ((le_max_right _ _).trans_lt hu) (lt_irrefl _)
      · exact h3 z hz ((le_max_left _ _).trans_lt hu)
    · refine ⟨u', h1, h2, fun z hz hu => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact not_lt.1 hs
      · exact h3 z hz hu

lemma list_above (F : List ℝ) {x v : ℝ} (h : x < v) :
    ∃ v', v' ≤ v ∧ x < v' ∧ ∀ s ∈ F, x < s → v' ≤ s := by
  induction F with
  | nil => exact ⟨v, le_rfl, h, by simp⟩
  | cons s F ih =>
    obtain ⟨v', h1, h2, h3⟩ := ih
    by_cases hs : x < s
    · refine ⟨min v' s, (min_le_left _ _).trans h1, lt_min h2 hs, fun z hz hu => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 z hz hu)
    · refine ⟨v', h1, h2, fun z hz hu => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd hu hs
      · exact h3 z hz hu

/-- The site at any layer strictly inside is the site at some rational time nearby. -/
lemma quiet_cut (hp : p.Valid Y none) {c : Layer} (hc : IsLayer none c) {u v : ℝ}
    (h1 : u < time c) (h2 : time c < v) :
    ∃ q : ℚ, u < q ∧ (q:ℝ) < v ∧ p.site (before q) = p.site c := by
  have post : ∀ d ∈ p.steps, d.post = after (time d.post) := by
    intro d hd
    obtain ⟨-, -, a, -, hr⟩ := hp.2.2.2.2.1 d hd
    obtain ⟨s, e, -, -, h, -⟩ := splice_required.mp hr
    rw [h]
    rfl
  have ho : CuttingPlanarity.Ordered p.steps := hp.2.2.2.1
  rcases hc with e | e | e
  · obtain ⟨u', h3, h4, h5⟩ := list_below (p.steps.map fun d => time d.post) h1
    obtain ⟨q, h6, h7⟩ := exists_rat_btwn h4
    refine ⟨q, h3.trans_lt h6, h7.trans h2, ?_⟩
    refine CuttingPlanarity.site_quiet ho ?_ fun d hd hlt => ?_
    · rw [e]
      exact Prod.Lex.le_iff.2 (.inl h7)
    · have h8 : (q:ℝ) ≤ time d.post := Prod.Lex.monotone_fst _ _ hlt.le
      have h9 := h5 _ (List.mem_map.2 ⟨d, hd, rfl⟩) (h6.trans_le h8)
      rw [e, post d hd]
      exact (Prod.Lex.toLex_mono ⟨h9, le_rfl⟩ : before (time c) ≤ before (time d.post)).trans_lt
        (splice_before_lt_after _)
  · obtain ⟨v', h3, h4, h5⟩ := list_above (p.steps.map fun d => time d.post) h2
    obtain ⟨q, h6, h7⟩ := exists_rat_btwn h4
    refine ⟨q, h1.trans h6, h7.trans_le h3, ?_⟩
    refine (CuttingPlanarity.site_quiet ho ?_ fun d hd hlt => ?_).symm
    · rw [e]
      exact Prod.Lex.le_iff.2 (.inl h6)
    · have h8 : time c < time d.post := by
        rw [e, post d hd] at hlt
        rcases Prod.Lex.lt_iff.1 hlt with h | h
        · exact h
        · exact absurd h.2 (lt_irrefl _)
      have h9 := h5 _ (List.mem_map.2 ⟨d, hd, rfl⟩) h8
      rw [post d hd]
      exact Prod.Lex.lt_iff.2 (.inl (h7.trans_le h9))
  · exact absurd rfl e.1

end Quiet

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {w : S × S} {p : History}

lemma piece_end (r f : ℝ) : -(f / (X.α:ℝ)) + (f-r) / X.α = -(r / X.α) := by ring

/-- A path over the ages from r to f, cut at an age m. -/
lemma cut_pieces (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2)) {r m f : ℝ}
    (hr : 0 ≤ r) (hrm : r < m) (hmf : m < f) (hq : ∀ z, ¬ Launch (film X w) (-(r / X.α)) z)
    (hp : slab (-(f / X.α)) ((f-r) / X.α) (film X w) p) :
    ∃ (q₁ q₂ : ℤ) (V₁ V₂ : Set ℤ),
      pieceOn X m (Ioc (X.physical m) (X.physical f)) p.start (p.site (before (-(m / X.α)))) q₁ V₁
        w.2 ∧
      pieceOn X r (Ioc (X.physical r) (X.physical m)) (p.site (before (-(m / X.α)))) p.finish q₂
        V₂ w.2 ∧ p.reward = q₁ + q₂ := by
  have hα : (0:ℝ) < X.α := X.pos
  have hm0 : 0 ≤ m := hr.trans hrm.le
  have hf0 : 0 ≤ f := hm0.trans hmf.le
  have hlast : p.last = after (-(r / X.α)) := by rw [hp.2.2, piece_end]
  have hfirst : p.first = before (-(f / X.α)) := hp.2.1
  have b1 : before (-(f / X.α)) ≤ before (-(m / X.α)) :=
    Prod.Lex.toLex_mono ⟨neg_le_neg (div_le_div_of_nonneg_right hmf.le hα.le), le_rfl⟩
  have b2 : before (-(m / X.α)) ≤ before (-(r / X.α)) :=
    Prod.Lex.toLex_mono ⟨neg_le_neg (div_le_div_of_nonneg_right hrm.le hα.le), le_rfl⟩
  have b3 := (splice_before_lt_after (-(r / X.α))).le
  have L (x : ℝ) : IsLayer none (before x) := .inl rfl
  have A1 := splice_restrict hc hp.1 (L _) (L _)
    (show p.Within (before (-(f / X.α))) (before (-(m / X.α))) from
      ⟨hfirst.le, b1, (b2.trans b3).trans hlast.ge⟩)
  have A2 := splice_restrict hc hp.1 (L _) (L _)
    (show p.Within (before (-(m / X.α))) (before (-(r / X.α))) from
      ⟨hfirst.le.trans b1, b2, b3.trans hlast.ge⟩)
  have s0 : p.start = p.site (before (-(f / X.α))) := by rw [splice_start hc hp.1, hfirst]
  have s1 : p.finish = p.site (before (-(r / X.α))) := by
    rw [History.finish, hlast]
    exact quiet_site hc hp.1 (hfirst.le.trans (b1.trans b2)) hlast.ge hq
  have hrew := splice_reward_cut hc hp.1 (a := before (-(m / X.α)))
    ⟨L _, hfirst.le.trans b1, (b2.trans b3).trans hlast.ge⟩
  rw [hfirst, hlast, quiet_reward hc hp.1 (L _) (hfirst.le.trans b1) b2 hlast.ge hq] at hrew
  have T1 := history_line hn (physical_lt X hm0 hmf).le
    (by rw [physical_real X hf0, physical_real X hm0]; exact A1.1)
  have T2 := history_line hn (physical_lt X hr hrm).le
    (by rw [physical_real X hm0, physical_real X hr]; exact A2.1)
  rw [A1.2.1, A1.2.2, ← s0] at T1
  rw [A2.2.1, A2.2.2, ← s1] at T2
  exact ⟨_, _, _, _, (piece_line hn).2 T1, (piece_line hn).2 T2, hrew⟩

/-- A path of the record over the ages from r to f is a path of the film. -/
lemma piece_film (hn : Graphical.good (X.N w.2)) {r f : ℝ} (hr : 0 ≤ r) (hrf : r < f)
    (hq : ∀ z, ¬ Launch (film X w) (-(r / X.α)) z) {x y q : ℤ} {V : Set ℤ}
    (h : pieceOn X r (Ioc (X.physical r) (X.physical f)) x y q V w.2) :
    ∃ p : History, slab (-(f / X.α)) ((f-r) / X.α) (film X w) p ∧ p.start = x ∧ p.finish = y ∧
      p.reward = q := by
  obtain ⟨p, hp, hx, hy, hz⟩ := line_history hn (physical_lt X hr hrf).le ((piece_line hn).1 h)
  rw [physical_real X (hr.trans hrf.le), physical_real X hr] at hp
  have hp' : panel (-(f / X.α)) ((f-r) / X.α) (film X w) p := by
    rw [panel, piece_end]
    exact hp
  have h1 := shut_panel (by rw [piece_end]; exact hq) hp'
  exact ⟨_, h1.1, hx, h1.2.trans hy, hz⟩

lemma cost_sum (X : Diagram S) (a b : ℝ) (q₁ q₂ : ℤ) :
    pathCost X (a+b) (q₁+q₂) = pathCost X a q₁ + pathCost X b q₂ := by
  unfold pathCost
  push_cast
  ring

/-- The two sides of E:mix-53 on one sample, for the sites and ages that the exits use. -/
structure Priceable (X : Diagram S) (Φ : ℝ → ℝ → ℝ) (D d ε N W l t z : ℝ) (ω : S) : Prop where
  lower : ∀ (r f : ℝ) (x y : ℤ), 0 ≤ r → r < f → f ≤ t →
    min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * W →
      CostsAtLeast X r f x y ((1-ε) * Φ (f-r) ((x:ℝ) - y) - N) ω
  upper : ∀ (r : ℝ) (x y : ℤ), 0 ≤ r → r + l ≤ t → |(x:ℝ) - z| ≤ (D-d) * W →
    |(y:ℝ) - z| ≤ (D-d) * W → Connects X r (r+l) x y ((1+ε) * Φ l ((x:ℝ) - y) + N) ω

variable {Φ : ℝ → ℝ → ℝ} {D d ε N W l t z r : ℝ}

/-- A path of low cost between inner sites stays in the cylinder. -/
lemma cheap_confined (hf : ExitFit Φ D d ε N W l) (hc : Cutting (film X w))
    (hn : Graphical.good (X.N w.2)) (hP : Priceable X Φ D d ε N W l t z w.2) (hr : 0 ≤ r)
    (hrl : r + l ≤ t) (hq : ∀ z, ¬ Launch (film X w) (-(r / X.α)) z)
    (hq' : ∀ z, ¬ Launch (film X w) (-((r+l) / X.α)) z)
    (hp : slab (-((r+l) / X.α)) (l / X.α) (film X w) p)
    (hi : p.start ∈ siteWindow z ((D-d)*W)) (hj : p.finish ∈ siteWindow z ((D-d)*W))
    (hcost : pathCost X l p.reward ≤ (1+ε) * Φ l ((p.start:ℝ) - p.finish) + N) :
    p.Confined none (siteWindow z (D*W)) := by
  by_contra hex
  have hα : (0:ℝ) < X.α := X.pos
  have e : -((r+l) / (X.α:ℝ)) + l / X.α = -(r / X.α) := by ring
  obtain ⟨c, hc', h1, h2, hout⟩ := exit_site hc hp hq' (by rw [e]; exact hq) hf.margin hf.width
    hi hj hex
  obtain ⟨q, h3, h4, h5⟩ := quiet_cut hp.1 hc'.1 h1 h2
  rw [e] at h4
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = -q * X.α := ⟨_, rfl⟩
  have e2 : (q:ℝ) = -(m / X.α) := by rw [hm]; field_simp
  rw [e2] at h3 h4 h5
  have hrm : r < m := (div_lt_div_iff_of_pos_right hα).1 (neg_lt_neg_iff.1 h4)
  have hml : m < r + l := (div_lt_div_iff_of_pos_right hα).1 (neg_lt_neg_iff.1 h3)
  have hp' : slab (-((r+l) / X.α)) ((r+l-r) / X.α) (film X w) p := by
    rwa [add_sub_cancel_left]
  obtain ⟨q₁, q₂, V₁, V₂, g1, g2, hrew⟩ := cut_pieces hc hn hr hrm hml hq hp'
  rw [h5] at g1 g2
  have between : ∀ {a b : ℝ}, Between X a b (Ioc (X.physical a) (X.physical b)) :=
    ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
  have hDW : (D-d)*W ≤ D*W :=
    mul_le_mul_of_nonneg_right (by linarith [hf.margin]) hf.width.le
  have hi' : |(p.start:ℝ) - z| ≤ (D-d)*W := hi
  have hj' : |(p.finish:ℝ) - z| ≤ (D-d)*W := hj
  have L1 := hP.lower m (r+l) p.start (p.site c) (hr.trans hrm.le) hml hrl
    ((min_le_left _ _).trans (hi'.trans hDW)) _ between _ _ g1
  have L2 := hP.lower r m (p.site c) p.finish hr hrm (hml.le.trans hrl)
    ((min_le_right _ _).trans (hj'.trans hDW)) _ between _ _ g2
  have hsum := cost_sum X (r+l-m) (m-r) q₁ q₂
  rw [← hrew, show r+l-m + (m-r) = l by ring] at hsum
  have hs := hf.split (s := r+l-m) (s' := m-r) (by linarith) (by linarith) (by ring) hi' hj' hout
  linarith [hf.noise]

/-- No path between inner sites gains from leaving the cylinder. -/
theorem exit_sample (hf : ExitFit Φ D d ε N W l) (hl : 0 < l) (hc : Cutting (film X w))
    (hn : Graphical.good (X.N w.2)) (hP : Priceable X Φ D d ε N W l t z w.2) (hr : 0 ≤ r)
    (hrl : r + l ≤ t) (hq : ∀ z, ¬ Launch (film X w) (-(r / X.α)) z)
    (hq' : ∀ z, ¬ Launch (film X w) (-((r+l) / X.α)) z) :
    ExitPiece (-((r+l) / X.α)) (l / X.α) z (D*W) ((D-d)*W) (film X w) := by
  intro q hsl hi hj
  by_cases hconf : q.Confined none (siteWindow z (D*W))
  · exact ⟨q, ⟨hsl, hconf⟩, rfl, rfl, le_rfl⟩
  obtain ⟨u, V, hu, hK⟩ := hP.upper r q.start q.finish hr hrl hi hj
    (Ioc (X.physical r) (X.physical (r+l))) Ioo_subset_Ioc_self Ioc_subset_Icc_self
  obtain ⟨p, hp, hx, hy, hz⟩ := piece_film hn hr (by linarith) hq hu
  rw [add_sub_cancel_left] at hp hK
  have hcost : pathCost X l p.reward ≤ (1+ε) * Φ l ((p.start:ℝ) - p.finish) + N := by
    rw [hx, hy, hz]
    exact hK
  refine ⟨p, ⟨hp, cheap_confined hf hc hn hP hr hrl hq hq' hp (by rw [hx]; exact hi)
    (by rw [hy]; exact hj) hcost⟩, hx, hy, ?_⟩
  have hlt := lt_of_not_ge fun h => hconf
    (cheap_confined hf hc hn hP hr hrl hq hq' hsl hi hj h)
  rw [hx, hy] at hcost
  have h1 := hcost.trans hlt.le
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  unfold pathCost at h1
  have h2 : X.d * (q.reward:ℝ) ≤ X.d * p.reward := by linarith
  exact_mod_cast le_of_mul_le_mul_left h2 hd

end OneSample

end TetrominoDeposition.Mix.Interior
