/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Control every
own-endpoint path in the two bands and read the midpoint events. Adapted from Shells,
Interior.ControlRange, Interior.ControlBand, Interior.MidSite, Interior.MidReads,
Interior.CoverReads.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofMiddle

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section ControlRange

def Controlled (a t y w b v d : ℝ) (J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ p, Own a t y w b X p → p.Confined none J ∧
    BoxCrossing v (a+t/8) (a+t/8+t/8) d J X
      (p.restrict (before (a+t/8)) (after (a+t/8+t/8))) ∧
    BoxCrossing v (a+3*t/4) (a+3*t/4+t/8) d J X
      (p.restrict (before (a+3*t/4)) (after (a+3*t/4+t/8)))

variable {X : AxisZ} {p : History} {a t s K C y v : ℝ} {S : Scales}

lemma control_range (hx : Cutting X) (ht : 0 < t) (hp : slab a t X p)
    (hi : p.start ∈ siteWindow y (K*S.W t)) (hr : RangeCost S v (t/8) C p) :
    p.Confined none (siteWindow y ((C+K)*S.W t)) := by
  have ha : p.On none p.first := ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  have hb : p.On none p.last := ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
  have htime : time p.last - time p.first = t := by
    rw [hp.2.2,hp.2.1]
    exact add_sub_cancel_left a t
  intro c hc
  have hd := (hr _ _ ha hb hp.1.2.2.1 (by rw [htime]; linarith)).2 c _ hc ha hc.2 ha.2
  rw [htime,← splice_start hx hp.1] at hd
  change |(p.site c : ℝ)-y| ≤ _
  rw [add_mul]
  exact (abs_sub_le _ (p.start:ℝ) _).trans (add_le_add hd hi)

lemma control_box {J : Set ℤ} (hx : Cutting X) (hp : slab a t X p)
    (hs : Slice a t s (t/8)) (hw : p.Confined none J) (hr : RangeCost S v (t/8) C p) :
    BoxCrossing v s (s+t/8) (C*S.B (t/8)) J X (cylPiece s (t/8) p) := by
  have h := hs.within hp
  refine ⟨⟨(hs.restrict hx hp).1,?_⟩,
    cyl_restrict hx hp.1 hw (.inl rfl) (.inr (.inl rfl)) h⟩
  have he : time (after (s+t/8)) - time (before s) = t/8 := add_sub_cancel_left s _
  have hu := (hr (before s) (after (s+t/8))
    ⟨.inl rfl,h.1,h.2.1.trans h.2.2⟩ ⟨.inr (.inl rfl),h.1.trans h.2.1,h.2.2⟩
    h.2.1 he.ge).1
  rw [he] at hu
  exact (le_abs_self _).trans hu

end ControlRange

section ControlBand

open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

lemma band_control (D : Data Ω) (hp : PairControl D.law D.read D.S D.v)
    (K δ : ℝ) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      D.law.real {ω | ¬ Controlled a t y (K*D.W t) (D.B t) D.v (C*D.B t)
        (siteWindow y (C*D.W t)) (D.read ω)} ≤ δ := by
  obtain ⟨C,hC,h⟩ := hp K hK δ hδ
  refine ⟨C+K,by linarith,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hu ht a y
  refine le_trans ?_ (hu a y)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hbad
  by_contra hg
  apply hbad
  intro p hp'
  have hr : RangeCost D.S D.v (t/8) C p := by
    by_contra hn
    exact hg ⟨p,hp',hn⟩
  have hs : slab a t (D.read ω) p := by
    obtain ⟨_,_,_,⟨_,_,_,hscore,_⟩,_⟩ := hp'
    exact hscore.1
  have hx := D.cut _ hω.1
  have hw := control_range hx ht hs hp'.1 hr
  have hd : C*D.B (t/8) ≤ (C+K)*D.B t :=
    mul_le_mul (by linarith) (D.physical.mono (show 0 < t/8 by linarith) ht (by linarith))
      (D.physical.pos _ (by linarith)).le (by linarith)
  have hv (s) (hh : Slice a t s (t/8)) :
      BoxCrossing D.v s (s+t/8) ((C+K)*D.B t) (siteWindow y ((C+K)*D.W t)) (D.read ω)
        (cylPiece s (t/8) p) := by
    obtain ⟨⟨hf,hc⟩,hf'⟩ := control_box hx hs hh hw hr
    exact ⟨⟨hf,hc.trans hd⟩,hf'⟩
  exact ⟨hw,hv _ (by constructor <;> linarith only [ht]),
    hv _ (by constructor <;> linarith only [ht])⟩

end ControlBand

section MidSite

variable {a t y w d : ℝ} {X : AxisZ} {i j z : ℤ}

lemma single_ends {p : History} {s : ℝ}
    (h : Scores (slab a t X) ((single i j).price 0) p s) :
    i = p.start ∧ j = p.finish := by
  obtain ⟨_,_,⟨_,he,_⟩,_⟩ := h
  exact Prod.mk.inj he

lemma mid_iff : z ∈ Mid a t y w d X ↔
    ∃ i ∈ siteWindow y w, ∃ j ∈ siteWindow y w, ∃ s : ℝ,
      Maximum (slab a t X) ((single i j).price 0) ↑s ∧
      ∃ p u, Scores (slab a t X) ((single i j).price 0) p u ∧ s-u ≤ d ∧
        p.site (middle a t) = z := by
  constructor
  · rintro ⟨p,⟨hi,hj,g,⟨s,u,hs,hu,rfl⟩,hd⟩,hz⟩
    exact ⟨_,hi,_,hj,s,hs,p,u,hu,hd,hz⟩
  · rintro ⟨i,hi,j,hj,s,hs,p,u,hu,hd,hz⟩
    obtain ⟨rfl,rfl⟩ := single_ends hu
    exact ⟨p,⟨hi,hj,_,⟨s,u,hs,hu,rfl⟩,hd⟩,hz⟩

lemma mid_reads (a t y w d : ℝ) (z : ℤ) :
    ∃ E, Reads (fun X => z ∈ Mid a t y w d X) E ∧ LocalSet a (a+t) E := by
  have h : Visible id (fun X => z ∈ Mid a t y w d X) := by
    simp only [mid_iff]
    refine Visible.ex fun i => (Visible.const _).and (Visible.ex fun j =>
      (Visible.const _).and ?_)
    refine seeMaximum measurable_id (measurable_const (a := (0 : Fin 1 → ℝ)))
      fun s hs => seeScore measurable_id measurable_const fun p u hp hu => ?_
    exact Visible.of_meas ((measurableSet_le (hs.sub hu) measurable_const).inter
      (measurableSet_eq_fun (hp.site _ (Diameter.layer_const _)) measurable_const))
  obtain ⟨E,hE,hr⟩ := h
  refine ⟨E,⟨hE,hr⟩,hE,fun X Y hX hY hs => propext ?_⟩
  change X ∈ E ↔ Y ∈ E
  simp only [hr _ hX,hr _ hY,mid_iff,same_slab hs]

end MidSite

section MidReads

lemma mid_eq {X Y : AxisZ} {a t : ℝ} (y w d : ℝ)
    (h : ∀ u ∈ Icc a (a+t), ∀ z : Cell.Tag, z.1 ∈ (univ : Set ℤ) →
      (Launch X u z ↔ Launch Y u z)) :
    Mid a t y w d X = Mid a t y w d Y := by
  ext z
  rw [mid_iff,mid_iff,same_slab h]

lemma near_reads (a t y w d h : ℝ) :
    ∃ E, ReadsPair (fun X => let Y := Mid a t y w d
          Near h (Y X.1) (Y X.2)) E ∧ PairLocal a (a+t) E := by
  choose A hA _hl using mid_reads a t y w d
  let E : Set Cell.Copies := {X | ∃ i, X.1 ∈ A i ∧ ∃ j, X.2 ∈ A j ∧ |(i:ℝ)-j| ≤ h}
  have hm : MeasurableSet E :=
    Graphical.test_exists fun i => ((hA i).1.preimage measurable_fst).inter
      (Graphical.test_exists fun j => ((hA j).1.preimage measurable_snd).inter
        (Graphical.test_const _))
  have he (X Y : AxisZ) (hx : RegularAxis X) (hy : RegularAxis Y) :
      (X,Y) ∈ E ↔ Near h (Mid a t y w d X) (Mid a t y w d Y) := by
    simp only [E,Near,mem_ofPred_eq,fun i => (hA i).2 X hx,fun j => (hA j).2 Y hy]
  refine ⟨E,⟨hm,fun X hx hy => he X.1 X.2 hx hy⟩,fun Y hy => ⟨⟨hm.preimage
    measurable_prodMk_right,?_⟩,⟨hm.preimage measurable_prodMk_left,?_⟩⟩⟩
  · intro U V hu hv hs
    change ((U,Y) ∈ E) = ((V,Y) ∈ E)
    exact propext (by rw [he _ _ hu hy,he _ _ hv hy,mid_eq y w d hs])
  · intro U V hu hv hs
    change ((Y,U) ∈ E) = ((Y,V) ∈ E)
    exact propext (by rw [he _ _ hy hu,he _ _ hy hv,mid_eq y w d hs])

end MidReads

section CoverReads

open Graphical (test_exists test_forall test_imp test_const)

lemma covered_reads (M : ℕ) (h a t y w d : ℝ) :
    ∃ E, Reads (fun X => ¬ Covered M h (Mid a t y w d X)) E := by
  choose A hA _hl using mid_reads a t y w d
  let B : Set AxisZ := {X | ∃ l : Fin M → ℤ, ∀ i, X ∈ A i →
    ∃ j, (i:ℝ) ∈ Icc (l j : ℝ) (l j+h)}
  have hm : MeasurableSet B := test_exists fun l => test_forall fun i =>
    test_imp (hA i).1 (test_const _)
  refine ⟨Bᶜ,hm.compl,fun X hX => ?_⟩
  simp only [mem_compl_iff,B,mem_ofPred_eq,Covered,fun i => (hA i).2 X hX]

end CoverReads

end TetrominoDeposition.Shells.Interior.BarIn
