/-
Le Chen. Reduce the slack and increase the tested width on the common support. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SeeWide

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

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

end TetrominoDeposition.Shells.Diameter
