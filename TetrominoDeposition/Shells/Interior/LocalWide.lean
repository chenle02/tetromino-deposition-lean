/-
Le Chen. Local exact readers on the middle slab at fixed prices. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Shells.Diameter.SeeWide
public import TetrominoDeposition.Shells.Diameter.SplicePersist

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data Uniform Wide WideAt Visible)

variable {a b c t : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma time_mono {x y : Layer} (h : x ≤ y) : time x ≤ time y := by
  rcases Prod.Lex.le_iff.mp h with h|h
  · exact h.le
  · exact le_of_eq h.1

lemma same_slab {X Y : AxisZ}
    (h : ∀ u ∈ Icc a (a+t), ∀ z : Cell.Tag, z.1 ∈ (univ : Set ℤ) →
      (Launch X u z ↔ Launch Y u z)) :
    slab a t X = slab a t Y := by
  funext p
  apply propext
  constructor
  · exact fun hp => Diameter.splice_persist hp fun u hl hr e =>
      h u ⟨time_mono hl,time_mono hr⟩ _ trivial
  · exact fun hp => Diameter.splice_persist hp fun u hl hr e =>
      (h u ⟨time_mono hl,time_mono hr⟩ _ trivial).symm

lemma local_wide (a T b w : ℝ) (l : Diameter.Layout m) (r : Fin m → ℝ) :
    ∃ E, Reads (Wide a T b w l r) E ∧ LocalSet a (a+T) E := by
  have H : Visible id (fun X => ∃ j,
      WideAt a T b w (Diameter.probe (before a) (after (a+T)) j X) l r X) :=
    Visible.ex fun j => Diameter.see_wide_at a T b w (Diameter.probe_read _ _ j) l
      measurable_id measurable_const
  obtain ⟨E,hE,hr⟩ := H.congr (F := Wide a T b w l r)
    fun _ hx => (Diameter.wide_probe_iff hx).symm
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

end TetrominoDeposition.Shells.Interior
