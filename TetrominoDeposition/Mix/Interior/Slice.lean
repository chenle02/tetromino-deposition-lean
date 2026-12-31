/-
Le Chen. Proof: one piece of the cylinder of L:mix-a59. Given that the
piece has no exit, two retained paths are close there and meet, up to three exceptions. The
numbers come before the space. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Control
public import TetrominoDeposition.Mix.InsideTarget
public import TetrominoDeposition.Mix.WideTarget
public import TetrominoDeposition.Shells.Interior.CylChance
public import TetrominoDeposition.Mix.Interior.Slide
import TetrominoDeposition.Shells.Interior.CylCompete
import TetrominoDeposition.Shells.Interior.CylCut
import TetrominoDeposition.Shells.Interior.CylWide
import TetrominoDeposition.Shells.Interior.ExteriorSum
import TetrominoDeposition.Shells.Diameter.SeeScore
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter (slab)
open Shells.Interior
open Shells.PanelShift

universe v

section Reading

variable {X Y : AxisZ} {a t r y w b c v : ℝ} {p : History}

/-- A path with ends in a window that costs more than c and that no path between the same ends
beats by more than b. -/
def Steep (v a t y w b c : ℝ) (X : AxisZ) : Prop :=
  ∃ p : History, slab a t X p ∧
    ((p.start ∈ siteWindow y w ∧ p.finish ∈ siteWindow y w ∧ c < v * t - p.reward) ∧
      ¬ ∃ q : History, slab a t X q ∧ q.start = p.start ∧ q.finish = p.finish ∧
        (p.reward:ℝ) + b < q.reward)

lemma slab_cost (hp : slab a t X p) : p.cost v = v * t - p.reward := by
  have h : p.duration = t := by
    change time p.last - time p.first = t
    rw [hp.2.1, hp.2.2]
    exact add_sub_cancel_left a t
  rw [History.cost, h]

lemma steep_sub (h : Follows a t r X Y) (hp : Steep v a t y w b c X) :
    Steep v (a+r) t y w b c Y := by
  obtain ⟨p, hp, ⟨h1, h2, h3⟩, h4⟩ := hp
  refine ⟨carry r p, carry_slab h hp, ⟨h1, ?_, by rwa [carry_reward]⟩, ?_⟩
  · rwa [carry_finish]
  rintro ⟨q, hq, hx, hy, hz⟩
  have hq' := carry_slab h.back hq
  rw [add_neg_cancel_right] at hq'
  rw [carry_finish] at hy
  rw [carry_reward] at hz
  exact h4 ⟨_, hq', hx, by rwa [carry_finish], by rwa [carry_reward]⟩

lemma steep_iff (h : Follows a t r X Y) :
    Steep v a t y w b c X ↔ Steep v (a+r) t y w b c Y := by
  refine ⟨steep_sub h, fun hp => ?_⟩
  have := steep_sub h.back hp
  rwa [add_neg_cancel_right] at this

lemma dear_steep (h : Dear v a t y w b c X) : Steep v a t y w b c X := by
  obtain ⟨p, hp, hc⟩ := h
  obtain ⟨h1, h2⟩ := own_best hp
  refine ⟨p, h1, ⟨hp.1, hp.2.1, by rwa [← slab_cost h1]⟩, ?_⟩
  rintro ⟨q, hq, hx, hy, hr⟩
  exact absurd (h2 q hq hx hy) (not_le.2 hr)

lemma steep_dear (hf : FiniteSearch X) (h : Steep v a t y w b c X) : Dear v a t y w b c X := by
  obtain ⟨p, h1, ⟨h2, h3, h4⟩, h5⟩ := h
  refine ⟨p, ⟨h2, h3, cyl_compete hf ⟨1, _, _, rfl⟩ (s := 0 + p.reward)
    ⟨h1, 0, ⟨0, rfl, rfl⟩, rfl⟩ ?_⟩, by rwa [slab_cost h1]⟩
  rintro q _ ⟨hq, u, ⟨i, he, rfl⟩, rfl⟩
  by_contra hn
  refine h5 ⟨q, hq, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm, ?_⟩
  linarith [not_le.1 hn]

lemma steep_reads : ∃ E, Reads (Steep v a t y w b c) E := by
  refine Diameter.Visible.path (Y := (id : AxisZ → AxisZ)) measurable_id fun p hp =>
    Diameter.Visible.and (Diameter.Visible.of_meas ?_)
      (Diameter.Visible.neg (Diameter.Visible.path measurable_id fun q hq =>
        Diameter.Visible.of_meas ?_))
  · have h1 : MeasurableSet {Y | (p Y).start ∈ siteWindow y w} :=
      hp.start (Set.to_countable (siteWindow y w)).measurableSet
    have h2 : MeasurableSet {Y | (p Y).finish ∈ siteWindow y w} :=
      hp.finish (Set.to_countable (siteWindow y w)).measurableSet
    exact h1.inter (h2.inter (measurableSet_lt measurable_const
      (measurable_const.sub hp.reward)))
  · exact (measurableSet_eq_fun hq.start hp.start).inter
      ((measurableSet_eq_fun hq.finish hp.finish).inter
        (measurableSet_lt (hp.reward.add measurable_const) hq.reward))

end Reading

/-- The costs of the near-best paths in any window of the film. -/
lemma dear_any {S : Type v} [MeasurableSpace S] {X : Diagram S} (D : FilmData X)
    {t y w b c δ : ℝ} (h : (X.law.prod X.law).real
      {ω | Dear (filmSpeed X) (-t) t y w b c (film X ω)} ≤ δ) (s : ℝ) :
    (X.law.prod X.law).real {ω | Dear (filmSpeed X) s t y w b c (film X ω)} ≤ δ := by
  have := X.prob
  have hsup := D.data.support
  rw [D.law, D.read] at hsup
  have e := event_shift D (t := t) (fun a Z => Steep (filmSpeed X) a t y w b c Z)
    (fun _ _ _ _ hF => steep_iff hF) s steep_reads
  refine (measureReal_mono fun ω hω => dear_steep hω).trans (e.trans_le (le_trans ?_ h))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hsup] with ω hω h' using steep_dear hω.2 h'

/-- **One piece.** The diameter allowance ρ is chosen from the costs and the close pairs, and then
the tolerance η. -/
theorem slice_low (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) (ho : UniformOrdinary.{v})
    (hw : UniformWide.{v}) (hl : UniformCloseLimit.{v}) {K δ H : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hH : 0 < H) : ∃ η ρ t₁ : ℝ, 0 < η ∧ 0 < ρ ∧ ρ ≤ H ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (D : FilmData X) (l A : ℝ), t₁ ≤ l →
        IsScale X l A → ∀ a T s : ℝ, Slice a T s (l / X.α) → ∀ (y : ℤ) (W w b : ℝ),
          w ≤ K * A ^ 2 → b ≤ η * (A / X.d) → ∀ (m : ℕ) (e : Fin m → ℤ × ℤ) (r : Fin m → ℝ),
            D.data.law.real {ω | SliceFail a T y W w b s (l / X.α) (ρ * A ^ 2) e r
              (D.data.read ω)} ≤ 3 * δ := by
  obtain ⟨M, t₁, hM, ht₁, h1⟩ := dear_low hs hr ho hK hδ
  obtain ⟨h₀, t₂, hh₀, ht₂, h2⟩ := hl (max K M) δ (hK.trans (le_max_left _ _)) hδ
  have hρ : 0 < min H h₀ := lt_min hH hh₀
  obtain ⟨N, hN, h3⟩ := hw K (min H h₀) δ hK hρ hδ
  obtain ⟨t₃, ht₃, h3⟩ := h3 N le_rfl
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hx : 0 < (N:ℝ) ^ (-(1:ℝ)/2) := Real.rpow_pos_of_pos hN0 _
  refine ⟨min 1 ((N:ℝ) ^ (-(1:ℝ)/2)), min H h₀, max t₁ (max t₂ t₃), lt_min one_pos hx, hρ,
    min_le_left _ _, ht₁.trans (le_max_left _ _), fun S _ X D l A hlt hA a T s hS y W w b hwK hb
      m e r => ?_⟩
  obtain ⟨g1, g2⟩ := max_le_iff.1 hlt
  obtain ⟨g2, g3⟩ := max_le_iff.1 g2
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hA0 : 0 < A := by linarith [hA.1]
  have hAd : 0 < A / X.d := div_pos hA0 hd
  have b1 : b ≤ A / X.d := hb.trans (mul_le_of_le_one_left hAd.le (min_le_left _ _))
  have b2 : b ≤ (N:ℝ) ^ (-(1:ℝ)/2) * (A / X.d) :=
    hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hAd.le)
  let U := {ω | TooWide a T y W w b s (l / X.α) (min H h₀ * A ^ 2) e r (D.data.read ω)}
  let V := {ω | Dear D.data.v s (l / X.α) y (K * A ^ 2) (A / X.d) (M * (A / X.d))
    (D.data.read ω)}
  obtain ⟨E, hE, hδE⟩ := h2 S X l A g2 hA s y
  rw [← D.law_eq, D.data.transport hE.1] at hδE
  let Z := {ω | D.data.read ω ∈ E}
  have hU : D.data.law.real U ≤ δ := by
    refine cyl_wide D.data (exterior_test D.data) hS hδ.le b2 (fun n f hh => ?_) e r
    rw [D.law_eq]
    exact h3 S X l A g3 hA s y n f
      fun i => ⟨le_trans (hh i).1 hwK, le_trans (hh i).2 hwK⟩
  have hV : D.data.law.real V ≤ δ := by
    have := dear_any D (h1 S X D l A g1 hA y) s
    change D.data.law.real {ω | Dear D.data.v s (l / X.α) y (K * A ^ 2) (A / X.d)
      (M * (A / X.d)) (D.data.read ω)} ≤ δ
    rwa [D.law, D.read, D.speed]
  have hall : D.data.law.real (U ∪ V ∪ Z) ≤ 3 * δ := by
    refine (measureReal_union_le _ _).trans
      ((add_le_add ((measureReal_union_le _ _).trans (add_le_add hU hV)) hδE).trans_eq ?_)
    ring
  refine le_trans ?_ hall
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.data.support] with ω hω h'
  obtain ⟨he, hn⟩ := h'
  by_cases hu : ω ∈ U
  · exact .inl (.inl hu)
  by_cases hv : ω ∈ V
  · exact .inl (.inr hv)
  right
  apply (hE.2 _ hω.1).mpr
  by_contra hh
  apply hn
  intro p q hp hq
  have hclose : (cylPiece s (l / X.α) p).Close (cylPiece s (l / X.α) q) none
      (min H h₀ * A ^ 2) :=
    Classical.byContradiction fun hx => hu ⟨he, p, q, hp, hq, hx⟩
  have cheap : ∀ {p : History}, Retained a T y W w b e r (D.data.read ω) p →
      slab s (l / X.α) (D.data.read ω) (cylPiece s (l / X.α) p) ∧
        (cylPiece s (l / X.α) p).start ∈ siteWindow y (max K M * A ^ 2) ∧
          (cylPiece s (l / X.α) p).cost (filmSpeed X) ≤ max K M * (A / X.d) := by
    intro p hp
    have ho := cyl_control hwK b1 hS (D.data.cut _ hω.1) hω.2 he hp
    refine ⟨(hS.restrict (D.data.cut _ hω.1) (cyl_slab hp)).1,
      ?_, ?_⟩
    · have h1 : |((cylPiece s (l / X.α) p).start : ℝ) - y| ≤ K * A ^ 2 := ho.1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    by_contra hc
    refine hv ⟨_, ho, ?_⟩
    rw [D.speed]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hAd.le).trans_lt (not_le.1 hc)
  obtain ⟨p1, p2, p3⟩ := cheap hp
  obtain ⟨q1, q2, q3⟩ := cheap hq
  refine ⟨hclose, fun hdis => hh ⟨_, _, p1, p2, p3, q1, q2, q3, hdis, fun c hc hc' => ?_⟩⟩
  exact (hclose c hc hc').trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

end TetrominoDeposition.Mix.Interior
