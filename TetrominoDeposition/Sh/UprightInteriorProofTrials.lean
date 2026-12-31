/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Bound the cost
of searching all frequent lists in the independent pair. Adapted from Shells,
Interior.TwinCount, Interior.TwinTrials, Interior.TwinBound.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofProduct
public import TetrominoDeposition.Sh.UprightInteriorProofRecord
public import TetrominoDeposition.Sh.UprightInteriorProofSeparation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section TwinCount

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma twin_count {U : ℝ} (hu : 0 < U) :
    ∃ p : ℝ, 0 < p ∧ ∀ {a t : ℝ}, 0 < t → ∀ E, TwinTrials D a t p E →
    ∀ (m : ℕ) (I : Finset ℤ),
      (D.μ.prod D.μ).real {Z | TwinRecord m I U (fun j i => Z ∈ E j i)} ≤
        I.card * Real.exp (-(m:ℝ)) := by
  obtain ⟨r,hr,hr',hw⟩ := twin_weight hu
  refine ⟨(r/2)^2,by positivity,?_⟩
  intro a t ht E he m I
  let Codes := {d : Fin m → ℤ // ∑ j, |(d j:ℝ)| ≤ U*m}
  let F (i : ℤ) (d : Codes) := twinFrequent E m (twinRead i d.val)
  have hf (i : ℤ) : (D.μ.prod D.μ).real (⋃ d, F i d) ≤ Real.exp (-(m:ℝ)) := by
    refine twin_union (F i) (Real.exp_pos _).le fun s => ?_
    let e : Codes ↪ (Fin m → ℤ) := ⟨Subtype.val,Subtype.val_injective⟩
    have hs : ∀ d ∈ s.map e, ∑ j, |(d j:ℝ)| ≤ U*m := by
      intro d hd
      obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hd
      exact c.property
    have hh := hw m _ hs
    rw [Finset.sum_map] at hh
    exact (Finset.sum_le_sum fun d _ =>
      twin_frequent D ht hr hr' he (twinRead i d.val) m).trans hh
  have hs : {Z | TwinRecord m I U (fun j i => Z ∈ E j i)} ⊆ ⋃ i ∈ I, ⋃ d, F i d := by
    rintro Z ⟨b,hi,hv,J,hJ,hc,hj⟩
    let d : Codes := ⟨twinCode m b,(twinCode_variation m b).trans_le hv⟩
    refine mem_iUnion₂.mpr ⟨_,hi,mem_iUnion.mpr ⟨d,J,hJ,hc,fun j h => ?_⟩⟩
    change Z ∈ E j (twinRead (b 0) (twinCode m b) j)
    rw [twinRead_code m b (Finset.mem_range.mp (hJ h))]
    exact hj j h
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le I (fun i => ⋃ d, F i d)).trans
      ((Finset.sum_le_sum (fun i _ => hf i)).trans_eq ?_))
  rw [Finset.sum_const,nsmul_eq_mul]

end TwinCount

section TwinTrials

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

abbrev twinReadout (ω : Ω × Ω) := (D.read ω.1,D.read ω.2)

lemma twin_map : MeasurePreserving (twinReadout D) (D.law.prod D.law) (D.μ.prod D.μ) :=
  (show MeasurePreserving D.read D.law D.μ from ⟨D.meas,rfl⟩).prod
    (show MeasurePreserving D.read D.law D.μ from ⟨D.meas,rfl⟩)

lemma twin_support : ∀ᵐ ω ∂D.law.prod D.law,
    RegularAxis (D.read ω.1) ∧ RegularAxis (D.read ω.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae D.support,
    Measure.quasiMeasurePreserving_snd.ae D.support] with ω h₁ h₂ using ⟨h₁.1,h₂.1⟩

lemma twin_trial {U p : ℝ} (hU : 0 < U) (hp : 0 < p) (hs : Separation D.μ D.S) :
    ∃ h b : ℝ, 0 < h ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop, ∀ a,
      ∃ E, TwinTrials D a t p E ∧
        ∀ j i, ReadsPair (TwinNear a t (D.W t) U (b*D.B t) (h*D.W t) j i) (E j i) := by
  obtain ⟨h,b,h₁,h₂,h₃⟩ := hs (twinRadius U) (by unfold twinRadius; linarith) p hp
  refine ⟨h,b,h₁,h₂,?_⟩
  filter_upwards [h₃] with t ht
  intro a
  choose F hm hf using ht
  let E (j : ℕ) (i : ℤ) := F (a+j*t) (binCenter (D.W t) i)
  have he (j i) : ReadsPair (TwinNear a t (D.W t) U (b*D.B t) (h*D.W t) j i) (E j i) :=
    hm _ _
  refine ⟨E,fun j i => ⟨(he _ _).1,?_,hf _ _⟩,he⟩
  intro Y hy
  have hx := he j i
  refine ⟨⟨hx.1.preimage measurable_prodMk_right,?_⟩,⟨hx.1.preimage measurable_prodMk_left,?_⟩⟩
  · intro V W hv hw hl
    change ((V,Y) ∈ E j i) = ((W,Y) ∈ E j i)
    apply propext
    rw [hx.2 _ hv hy,hx.2 _ hw hy]
    simp only [TwinNear,mid_eq (a := a+j*t) (t := t) (binCenter (D.W t) i)
      (twinRadius U * D.W t) (b*D.B t) hl]
  · intro V W hv hw hl
    change ((Y,V) ∈ E j i) = ((Y,W) ∈ E j i)
    apply propext
    rw [hx.2 _ hy hv,hx.2 _ hy hw]
    simp only [TwinNear,mid_eq (a := a+j*t) (t := t) (binCenter (D.W t) i)
      (twinRadius U * D.W t) (b*D.B t) hl]

end TwinTrials

section TwinBound

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

def TwinHit (K U h b : ℝ) (m : ℕ) (a t : ℝ) (Z : Cell.Copies) : Prop :=
  TwinRecord m (Diameter.grid (K*m+1)) U
    (fun j i => TwinNear a t (D.W t) U (b*D.B t) (h*D.W t) j i Z)

lemma twin_bound {K U : ℝ} (hK : 0 ≤ K) (hU : 0 < U) (hs : Separation D.μ D.S) :
    ∃ h b : ℝ, 0 < h ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop, ∀ (m : ℕ) (a : ℝ),
      (D.law.prod D.law).real {ω | TwinHit D K U h b m a t (twinReadout D ω)} ≤
        twinRate K m := by
  obtain ⟨p,hp,hc⟩ := twin_count D hU
  obtain ⟨h,b,h₁,h₂,h₃⟩ := twin_trial D hU hp hs
  refine ⟨h,b,h₁,h₂,?_⟩
  filter_upwards [h₃,eventually_gt_atTop (0:ℝ)] with t ht ht'
  intro m a
  obtain ⟨E,he,hr⟩ := ht a
  have hb := hc ht' E he m (Diameter.grid (K*m+1))
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right (grid_card
    (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg m)))) (Real.exp_pos _).le))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← (twin_map D).map_eq]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (twin_map D).measurable.aemeasurable _)
  filter_upwards [twin_support D] with ω hω
  rintro ⟨u,h₄,h₅,J,hJ,hj,hh⟩
  exact ⟨u,h₄,h₅,J,hJ,hj,fun j hi =>
    ((hr j (u j)).2 (twinReadout D ω) hω.1 hω.2).mpr (hh j hi)⟩

end TwinBound

end TetrominoDeposition.Shells.Interior.BarIn
