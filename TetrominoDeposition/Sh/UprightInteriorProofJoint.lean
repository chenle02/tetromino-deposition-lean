/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. One local
measurable failure event for every price vector and arbitrary independent laws. Adapted from
Shells, Interior.CylScore, Interior.CylFail, Interior.CylPriced.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofTables
public import TetrominoDeposition.Sh.UprightInteriorProofModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section CylScore

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ}
  {a T y W : ℝ} {m : ℕ} {e : Fin m → ℤ × ℤ} {r : Ω → Fin m → ℝ}

lemma cyl_scored (hY : Measurable Y) (hr : Measurable r)
    {E : Ω → History → ℝ → Prop}
    (h : ∀ p u, ObservedBar Y p → Measurable u → Visible Y (fun w => E w (p w) (u w))) :
    Visible Y (fun w => ∃ p u, Scores (Confined a T y W (Y w)) (Pairs e (r w)) p u ∧
      E w p u) := by
  have hh : Visible Y (fun w => ∃ p, InBand (before a) (after (a+T))
      (siteWindow y W) (Y w) p ∧ ∃ i, e i = (p.start,p.finish) ∧
        E w p (r w i + p.barPay)) := by
    refine cyl_visible hY fun p hp => Visible.ex fun i =>
      Visible.and (Visible.of_meas (measurableSet_eq_fun measurable_const
        (hp.start.prodMk hp.finish))) (h p _ hp ?_)
    exact ((measurable_pi_apply i).comp hr).add hp.paid
  refine hh.congr fun _ _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,i,hi,he⟩
    exact ⟨p,_,⟨hp,_,⟨i,hi,rfl⟩,rfl⟩,he⟩
  rintro ⟨p,_,⟨hp,_,⟨i,hi,rfl⟩,rfl⟩,he⟩
  exact ⟨p,hp,i,hi,he⟩

lemma cyl_max (hY : Measurable Y) (hr : Measurable r) {E : Ω → ℝ → Prop}
    (h : ∀ u, Measurable u → Visible Y (fun w => E w (u w))) :
    Visible Y (fun w => ∃ u : ℝ, Maximum (Confined a T y W (Y w)) (Pairs e (r w)) ↑u ∧
      E w u) := by
  have H : Visible Y (fun w => ∃ p s, Scores (Confined a T y W (Y w)) (Pairs e (r w)) p s ∧
      (¬ ∃ q t, Scores (Confined a T y W (Y w)) (Pairs e (r w)) q t ∧ s < t) ∧ E w s) := by
    refine cyl_scored hY hr fun _ s _ hs => Visible.and (Visible.neg ?_) (h s hs)
    exact cyl_scored hY hr fun _ _ _ ht => Visible.of_meas (measurableSet_lt hs ht)
  refine H.congr fun _ _ => ⟨?_,?_⟩
  · rintro ⟨p,s,hp,hn,he⟩
    exact ⟨s,maximum_iff.mpr ⟨⟨p,hp⟩,fun q t hq =>
      le_of_not_gt fun h' => hn ⟨q,t,hq,h'⟩⟩,he⟩
  rintro ⟨s,hm,he⟩
  obtain ⟨⟨p,hp⟩,hh⟩ := maximum_iff.mp hm
  exact ⟨p,s,hp,fun ⟨q,t,hq,ht⟩ => ht.not_ge (hh _ _ hq),he⟩

end CylScore

section CylFail

variable {a T y W w b h l : ℝ} {m : ℕ} {e : Fin m → ℤ × ℤ}
  {r : Fin m → ℝ} {X : AxisZ}

lemma cyl_fail_iff (hX : RegularAxis X) (hl : 0 < l) :
    Fail a T y W w b h l e r X ↔
      ∃ z : ℝ, Maximum (Confined a T y W X) (Pairs e r) ↑z ∧
      ∃ p s, Scores (Confined a T y W X) (Pairs e r) p s ∧
        z-s ≤ b ∧ Probed (before a) (after (a+T)) (siteWindow y w) X p ∧
      ∃ q u, Scores (Confined a T y W X) (Pairs e r) q u ∧
        z-u ≤ b ∧ Probed (before a) (after (a+T)) (siteWindow y w) X q ∧
        ¬ (cylClose a T h X p q ∧ cylOften a T l X p q) := by
  constructor
  · rintro ⟨p,q,⟨⟨_,⟨z,s,hm,hp,rfl⟩,hb⟩,hc⟩,⟨hq,hq'⟩,hf⟩
    obtain ⟨u,hu,hb'⟩ := (contender_at hm).mp hq
    rw [cyl_close_iff hX hp.1.1 hu.1.1,cyl_often_iff hX hp.1.1 hu.1.1 hl] at hf
    exact ⟨z,hm,p,s,hp,hb,(cyl_confines_iff hX hp.1.1).mp hc,
      q,u,hu,hb',(cyl_confines_iff hX hu.1.1).mp hq',hf⟩
  rintro ⟨z,hm,p,s,hp,hb,hc,q,u,hu,hb',hq',hf⟩
  rw [← cyl_close_iff hX hp.1.1 hu.1.1,← cyl_often_iff hX hp.1.1 hu.1.1 hl] at hf
  exact ⟨p,q,⟨(contender_at hm).mpr ⟨s,hp,hb⟩,(cyl_confines_iff hX hp.1.1).mpr hc⟩,
    ⟨(contender_at hm).mpr ⟨u,hu,hb'⟩,(cyl_confines_iff hX hu.1.1).mpr hq'⟩,hf⟩

lemma cyl_visible_fail (hl : 0 < l) :
    Visible Prod.snd (fun z : (Fin m → ℝ) × AxisZ => Fail a T y W w b h l e z.1 z.2) := by
  refine Visible.congr ?_ (fun z hx =>
    (cyl_fail_iff (a := a) (T := T) (y := y) (W := W) (w := w) (b := b) (h := h)
      (e := e) (r := z.1) hx hl).symm)
  refine cyl_max measurable_snd measurable_fst fun z hz => ?_
  refine cyl_scored measurable_snd measurable_fst fun p s hp hs =>
    Visible.and (Visible.of_meas (measurableSet_le (hz.sub hs) measurable_const))
      (Visible.and (cyl_probed measurable_snd hp.toObserved _ _ _) ?_)
  refine cyl_scored measurable_snd measurable_fst fun q u hq hu =>
    Visible.and (Visible.of_meas (measurableSet_le (hz.sub hu) measurable_const))
      (Visible.and (cyl_probed measurable_snd hq.toObserved _ _ _) (Visible.neg ?_))
  exact (look_close measurable_snd hp.toObserved hq.toObserved).and
    (look_often measurable_snd hp.toObserved hq.toObserved)

end CylFail

section CylPriced

variable {Ω : Type*} [MeasurableSpace Ω] {a T y W w b h l ξ : ℝ}
  {m : ℕ} {e : Fin m → ℤ × ℤ}

lemma cyl_local (r : Fin m → ℝ) :
    (Region.mk a (a+T) (siteWindow y W)).Local (Fail a T y W w b h l e r) := by
  intro X Y _ _ he
  have he' : Confined a T y W X = Confined a T y W Y := by
    funext p
    apply propext
    constructor
    · rintro ⟨hp,hc⟩
      exact ⟨cyl_persist hp hc he,hc⟩
    rintro ⟨hp,hc⟩
    exact ⟨cyl_persist hp hc (fun t ht z hz => (he t ht z hz).symm),hc⟩
  unfold Fail Retained
  rw [he']

lemma cyl_priced (D : Data Ω) (hl : 0 < l) (hx : 0 ≤ ξ)
    (hb : ∀ r, D.law.real {ω | Fail a T y W w b h l e r (D.read ω)} ≤ ξ) :
    Priced D.μ a T y W w b h l ξ e := by
  obtain ⟨A,hA,ha⟩ := cyl_visible_fail (a := a) (T := T) (y := y)
    (W := W) (w := w) (b := b) (h := h) (e := e) hl
  have hh (X : AxisZ) (hX : RegularAxis X) (r : Fin m → ℝ) :
      (r,X) ∈ A ↔ Fail a T y W w b h l e r X := ha (r,X) hX
  have hk (r : Fin m → ℝ) : D.μ.real {X | (r,X) ∈ A} ≤ ξ := by
    have hm : MeasurableSet {X | (r,X) ∈ A} := hA.preimage measurable_prodMk_left
    rw [D.transport hm]
    refine le_trans ?_ (hb r)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hω
    exact (hh (D.read ω) hω.1 r).mp
  refine ⟨A,hA,hh,?_,hk,fun ν _ => joint_product hA hx hk ν⟩
  intro r X Y hX hY he
  apply propext
  change (r,X) ∈ A ↔ (r,Y) ∈ A
  rw [hh X hX r,hh Y hY r]
  exact iff_of_eq (cyl_local (e := e) (w := w) (b := b) (h := h) (l := l) r X Y hX hY he)

end CylPriced

end TetrominoDeposition.Shells.Interior.BarIn
