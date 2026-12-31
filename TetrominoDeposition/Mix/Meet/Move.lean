/-
Le Chen. Proof of L:mix-meet, third part: the event that some contender
costs much over a fixed piece is measurable and moves with the launches. So it has the same
probability over the window (0, t) as over (-t, 0), where the bounds of L:mix-a44 are read.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Meet.Cluster
public import TetrominoDeposition.Mix.Interior.Slide
import TetrominoDeposition.Shells.Diameter.SeeMaximum
import TetrominoDeposition.Shells.GainPeak

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Meet

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Shells.PanelShift
open Interior (Follows FilmData carry_slab carry_scores scores_carry carry_cost)

universe v

variable {X Y : AxisZ} {a t r v o l b d : ℝ} {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}

/-- Some contender over the window from a costs more than d over the piece of length l at the
distance o from the start. -/
def Dear (v t o l b d : ℝ) (site : Fin m → ℤ) (offer : Fin m → ℝ) (a : ℝ) (X : AxisZ) : Prop :=
  ∃ p, Contender (slab a t X) (Free site offer) b p ∧
    d < (p.restrict (before (a+o)) (after (a+o+l))).cost v

lemma dear_zero : Dear v t o l b d site offer 0 X ↔ DearPiece v t o l b d site offer X := by
  unfold Dear DearPiece
  rw [zero_add]

lemma carry_restrict (r : ℝ) (p : History) (x y : Layer) :
    (carry r p).restrict (slide r x) (slide r y) = carry r (p.restrict x y) := by
  change History.mk _ _ ((carry r p).site (slide r x)) ((p.steps.map (entry r)).filter _) =
    History.mk _ _ (p.site x) ((p.steps.filter _).map (entry r))
  rw [carry_site, List.filter_map]
  refine congrArg (fun s => History.mk _ _ _ (s.map (entry r))) (List.filter_congr fun e _ => ?_)
  exact decide_eq_decide.mpr (and_congr (lt_iff_lt_of_le_iff_le slide_le) slide_le)

lemma carry_contender {f : Price} {p : History} (h : Follows a t r X Y)
    (hp : Contender (slab a t X) f b p) : Contender (slab (a+r) t Y) f b (carry r p) := by
  obtain ⟨e, ⟨u, s, hm, hs, he⟩, hd⟩ := hp
  refine ⟨e, ⟨u, s, ?_, carry_scores h hs, he⟩, hd⟩
  rw [Maximum] at hm ⊢
  rw [← scores_carry h]
  exact hm

lemma dear_sub (h : Follows a t r X Y) (hp : Dear v t o l b d site offer a X) :
    Dear v t o l b d site offer (a+r) Y := by
  obtain ⟨p, hp, hd⟩ := hp
  refine ⟨carry r p, carry_contender h hp, ?_⟩
  rw [show a+r+o = a+o+r by ring, show a+o+r+l = a+o+l+r by ring, ← slide_before, ← slide_after,
    carry_restrict, carry_cost]
  exact hd

lemma dear_iff (h : Follows a t r X Y) :
    Dear v t o l b d site offer a X ↔ Dear v t o l b d site offer (a+r) Y := by
  refine ⟨dear_sub h, fun hp => ?_⟩
  have := dear_sub h.back hp
  rwa [add_neg_cancel_right] at this

/-- The event is measurable on regular records. -/
lemma dear_reads (v t o l b d : ℝ) (site : Fin m → ℤ) (offer : Fin m → ℝ) (a : ℝ) :
    ∃ E, Reads (Dear v t o l b d site offer a) E := by
  let x := before a
  let y := after (a+t)
  let g := before (a+o)
  let h := after (a+o+l)
  have cast : Measurable (fun n : ℤ => (n:ℝ)) := measurable_of_countable _
  have H : Visible (id : AxisZ → AxisZ) (fun X => ∃ s : ℝ,
      Maximum (slab a t (id X)) ((Layout.free site).price offer) ↑s ∧
        ∃ i, X ∈ readSet x y i ∧ ∃ k, site k = (readHistory x y i X).start ∧
          s - (offer k + ((readHistory x y i X).reward:ℝ)) ≤ b ∧
          d < v * (time h - time g) - (((readHistory x y i X).restrict g h).reward:ℝ)) := by
    refine Visible.maximum measurable_id measurable_const fun s hs => Visible.ex fun i =>
      (Visible.of_meas (readSet_meas x y i)).and (Visible.ex fun k =>
        (Visible.of_meas (measurableSet_eq_fun measurable_const (read_start x y i))).and
        ((Visible.of_meas (measurableSet_le (hs.sub (measurable_const.add
          (cast.comp (read_reward x y i)))) measurable_const)).and
        (Visible.of_meas (measurableSet_lt measurable_const (measurable_const.sub
          (cast.comp (GainPeak.restrict_read x y i (layer_const g) (layer_const h))))))))
  refine H.congr fun X hX => ⟨?_, ?_⟩
  · rintro ⟨s, hm, i, hi, k, hk, hs, hd⟩
    exact ⟨_, (contender_at hm).mpr
      ⟨_, scores_iff.mpr ⟨readHistory_valid hX hi, k, hk, rfl⟩, hs⟩, hd⟩
  · rintro ⟨p, ⟨_, ⟨s, u, hm, hs, rfl⟩, hb⟩, hd⟩
    obtain ⟨hsl, k, hk, rfl⟩ := (scores_iff (l := Layout.free site)).mp hs
    obtain ⟨i, hi, rfl⟩ := (readHistory_iff hX).mp hsl
    exact ⟨s, hm, i, hi, k, hk, hb, hd⟩

/-- The change of origin. -/
theorem dear_shift {S : Type v} [MeasurableSpace S] {Z : Diagram S} (D : FilmData Z)
    (v t o l b d : ℝ) (site : Fin m → ℤ) (offer : Fin m → ℝ) :
    (Z.law.prod Z.law).real {ω | DearPiece v t o l b d site offer (film Z ω)} =
      (Z.law.prod Z.law).real {ω | Dear v t o l b d site offer (-t) (film Z ω)} := by
  simp only [← dear_zero]
  exact Interior.event_shift D (Dear v t o l b d site offer) (fun _ _ _ _ h => dear_iff h) 0
    (dear_reads v t o l b d site offer (-t))

end TetrominoDeposition.Mix.Meet
