/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Specialization,
locality and integration over independent prices. Adapted from Shells,
Diameter.SpecializeWide, Interior.LocalWide.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofModel
public import TetrominoDeposition.Sh.UprightInteriorProofObserve

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section Specialize

variable {Ω : Type*} [MeasurableSpace Ω] {a T b b' w w' c δ : ℝ} {m : ℕ} {l : Layout m}

lemma specialize_wide {X : AxisZ} {r : Fin m → ℝ} (hb : b' ≤ b) (hw : w ≤ w')
    (h : Wide a T b' w' l r X) : Wide a T b w l r X := by
  obtain ⟨x,p,q,⟨d,hd,hd'⟩,⟨e,he,he'⟩,hp,hq,hu⟩ := h
  exact ⟨x,p,q,⟨d,hd,hd'.trans hb⟩,⟨e,he,he'.trans hb⟩,hp,hq,hw.trans_lt hu⟩

lemma Data.uniform_wide (D : Data Ω) (hu : Uniform D.μ c (Wide a T b w l))
    (hb : b' ≤ b) (hw : w ≤ w') (hd : 0 ≤ δ) (hc : c ≤ δ) :
    Uniform D.μ δ (Wide a T b' w' l) := by
  obtain ⟨A,hA,hE,h,_⟩ := hu
  apply D.uniform (wide_joint _ _ _ _ _) hd
  intro r
  have hr := h r
  have hm : MeasurableSet {X | (r,X) ∈ A} := hA.preimage measurable_prodMk_left
  rw [D.transport hm] at hr
  refine le_trans ?_ (hr.trans hc)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω he
  exact (hE (D.read ω) hω.1 hω.2 r).mpr (specialize_wide hb hw he)

end Specialize

section Local

variable {a b c t : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma local_wide (a T b w : ℝ) (l : Diameter.Layout m) (r : Fin m → ℝ) :
    ∃ E, Reads (Wide a T b w l r) E ∧ LocalSet a (a+T) E := by
  have H : Visible id (fun X => ∃ j,
      WideAt a T b w (Diameter.probe (before a) (after (a+T)) j X) l r X) :=
    Visible.ex fun j => see_wide_at a T b w (Diameter.probe_read _ _ j) l
      measurable_id measurable_const
  obtain ⟨E,hE,hr⟩ := H.congr (F := Wide a T b w l r)
    fun _ hx => (wide_probe_iff hx).symm
  refine ⟨E,⟨hE,hr⟩,hE,fun X Y hX hY hs => propext ?_⟩
  change X ∈ E ↔ Y ∈ E
  rw [hr X hX,hr Y hY]
  unfold Wide WideAt
  rw [same_slab hs]

lemma uniform_reads (D : Data Ω) {R : Type} [MeasurableSpace R]
    {E : R → AxisZ → Prop} {A : Set AxisZ} {r : R}
    (hu : Uniform D.μ b E) (ha : Reads (E r) A) :
    D.μ.real A ≤ b := by
  obtain ⟨F,hm,hf,hb,_⟩ := hu
  refine le_trans ?_ (hb r)
  have hs : MeasurableSet {X | (r,X) ∈ F} := hm.preimage measurable_prodMk_left
  rw [D.transport ha.1,D.transport hs]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω
  exact fun h => (hf _ hω.1 hω.2 r).mpr ((ha.2 _ hω.1).mp h)

end Local

end TetrominoDeposition.Shells.Interior.BarIn
