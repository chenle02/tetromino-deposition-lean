/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(SeeScore, SeeMaximum, SeeWide).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Offers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

section

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

private lemma script_pay (a b : Layer) (k : Script) :
    Measurable (fun X => pay (readHistory a b k X)) := by
  simp only [pay, Bar.historyReward, readHistory, List.map_map, Function.comp_def,
    Diameter.readDecision, Bar.actionReward]
  exact measurable_const

/-- Observable quantities of one candidate, before testing validity. -/
structure ReadPay (Y : Ω → AxisZ) (p : Ω → History) : Prop where
  start : Measurable (fun x => (p x).start)
  finish : Measurable (fun x => (p x).finish)
  reward : Measurable (fun x => pay (p x))
  site : ∀ c, LayerRead c → Measurable (fun x => (p x).site (c (Y x)))

lemma Sight.path (hY : Measurable Y) {c d : Layer} {E : Ω → History → Prop}
    (h : ∀ p, ReadPay Y p → Visible Y (fun x => E x (p x))) :
    Visible Y (fun x => ∃ p : History, p.Across (Y x) none c d ∧ E x p) := by
  have H : Visible Y (fun x => ∃ i, Y x ∈ readSet c d i ∧ E x (readHistory c d i (Y x))) := by
    refine Visible.ex fun i => Visible.and (Visible.of_meas ((readSet_meas c d i).preimage hY))
      (h _ ⟨(read_start c d i).comp hY,(read_finish c d i).comp hY,
        (script_pay c d i).comp hY,
        fun u hu => (read_site c d i hu).comp hY⟩)
  refine H.congr fun x hx => ⟨?_,?_⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,readHistory_valid hx hi,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨i,hi,he⟩

lemma Sight.score (hY : Measurable Y) (hr : Measurable r)
    {E : Ω → History → ℝ → Prop}
    (h : ∀ p s, ReadPay Y p → Measurable s → Visible Y (fun x => E x (p x) (s x))) :
    Visible Y (fun x => ∃ p s, Offered (slab a T (Y x)) (l.price (r x)) p s ∧ E x p s) := by
  have H : Visible Y (fun x => ∃ p : History,
      p.Across (Y x) none (before a) (after (a+T)) ∧
        ∃ i, l.admits i p.start p.finish ∧ E x p (r x i + pay p)) := by
    refine Sight.path hY fun p hp => Visible.ex fun i =>
      (Visible.admits i hp.start hp.finish).and (h p _ hp ?_)
    exact ((measurable_pi_apply i).comp hr).add hp.reward
  refine H.congr fun x _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,i,hi,he⟩
    exact ⟨p,_,scores_iff.mpr ⟨hp,i,hi,rfl⟩,he⟩
  · rintro ⟨p,s,hp,he⟩
    obtain ⟨h',i,hi,rfl⟩ := scores_iff.mp hp
    exact ⟨p,h',i,hi,he⟩

end

section

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

lemma Sight.maximum (hY : Measurable Y) (hr : Measurable r) {E : Ω → ℝ → Prop}
    (h : ∀ s, Measurable s → Visible Y (fun x => E x (s x))) :
    Visible Y (fun x => ∃ s : ℝ, Opt (slab a T (Y x)) (l.price (r x)) s ∧ E x s) := by
  have H : Visible Y (fun x => ∃ p s, Offered (slab a T (Y x)) (l.price (r x)) p s ∧
      (¬ ∃ q t, Offered (slab a T (Y x)) (l.price (r x)) q t ∧ s < t) ∧ E x s) := by
    refine Sight.score hY hr fun _ s _ hs => Visible.and (Visible.neg ?_) (h s hs)
    exact Sight.score hY hr fun _ _ _ ht => Visible.of_meas (measurableSet_lt hs ht)
  refine H.congr fun x _ => ⟨?_,?_⟩
  · rintro ⟨p,s,hp,hn,he⟩
    exact ⟨s,maximum_iff.mpr ⟨⟨p,hp⟩,fun q t hq =>
      le_of_not_gt fun h' => hn ⟨q,t,hq,h'⟩⟩,he⟩
  · rintro ⟨s,hm,he⟩
    obtain ⟨⟨p,hp⟩,hh⟩ := maximum_iff.mp hm
    exact ⟨p,s,hp,fun ⟨q,t,hq,ht⟩ => ht.not_ge (hh _ _ hq),he⟩

lemma hits_joint (a T b : ℝ) (l : Layout m) : Joint (Hits a T b l) := by
  apply Visible.joint
  unfold Hits
  refine Sight.maximum measurable_snd (measurable_fst.comp measurable_fst) fun s hs => ?_
  have hz : Measurable (fun x : ((Fin m → ℝ) × ℝ) × AxisZ => x.1.2) :=
    measurable_snd.comp measurable_fst
  exact Visible.of_meas ((measurableSet_le hz hs).inter
    (measurableSet_le hs (hz.add measurable_const)))

end

section

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

lemma see_wide_at (a T b w : ℝ) {c : AxisZ → Layer} (hc : LayerRead c) (l : Layout m)
    (hY : Measurable Y) (hr : Measurable r) :
    Visible Y (fun x => WideAt a T b w (c (Y x)) l (r x) (Y x)) := by
  simp only [wide_at_iff]
  refine Visible.and (Visible.of_meas ((hc.ordinary.inter
    (hc.inside (before a) (after (a+T)))).preimage hY)) ?_
  refine Sight.maximum hY hr fun s hs => Sight.score hY hr fun p u hp hu =>
    Visible.and (Visible.of_meas (measurableSet_le (hs.sub hu) measurable_const)) ?_
  refine Sight.score hY hr fun q v hq hv =>
    Visible.and (Visible.of_meas (measurableSet_le (hs.sub hv) measurable_const)) ?_
  have hd := measurable_of_countable (fun i : ℤ × ℤ => |(i.1:ℝ) - i.2|)
  exact Visible.of_meas (measurableSet_lt measurable_const
    (hd.comp ((hp.site c hc).prodMk (hq.site c hc))))

lemma wide_at_joint (a T b w : ℝ) (c : Layer) (l : Layout m) :
    Joint (WideAt a T b w c l) :=
  Visible.joint (see_wide_at a T b w (layer_const c) l measurable_snd measurable_fst)

lemma wide_joint (a T b w : ℝ) (l : Layout m) : Joint (Wide a T b w l) := by
  apply Visible.joint
  have H : Visible Prod.snd (fun x : (Fin m → ℝ) × AxisZ => ∃ j,
      WideAt a T b w (probe (before a) (after (a+T)) j x.2) l x.1 x.2) :=
    Visible.ex fun j => see_wide_at a T b w (probe_read _ _ j) l measurable_snd measurable_fst
  exact H.congr fun _ hx => (wide_probe_iff hx).symm

end

end TetrominoDeposition.Sh.Upright.Priced.Core
