/-
Le Chen. Uniformity and locality of the cylinder estimate. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylFail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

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

end TetrominoDeposition.Shells.Interior
