/-
Le Chen. Measurable search for a confined path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylConfined

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ}

def InBand (a b : Layer) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none a b ∧ p.Confined none J

def Probed (a b : Layer) (J : Set ℤ) (X : AxisZ) (p : History) : Prop :=
  ∀ j, probe a b j X ∈ Icc a b → p.site (probe a b j X) ∈ J

lemma cyl_probed (hY : Measurable Y) {p : Ω → History} (hp : Observed Y p)
    (a b : Layer) (J : Set ℤ) : Visible Y (fun w => Probed a b J (Y w) (p w)) := by
  refine Visible.all fun j => Visible.imp (Visible.of_meas
    (((probe_read a b j).inside a b).preimage hY)) ?_
  exact Visible.of_meas ((hp.site _ (probe_read a b j)) (Set.to_countable J).measurableSet)

lemma cyl_visible (hY : Measurable Y) {a b : Layer} {J : Set ℤ} {E : Ω → History → Prop}
    (h : ∀ p, Observed Y p → Visible Y (fun w => E w (p w))) :
    Visible Y (fun w => ∃ p, InBand a b J (Y w) p ∧ E w p) := by
  have H : Visible Y (fun w => ∃ p, p.Across (Y w) none a b ∧
      Probed a b J (Y w) p ∧ E w p) :=
    Visible.path hY fun p hp => (cyl_probed hY hp a b J).and (h p hp)
  refine H.congr fun w hw => ⟨?_,?_⟩
  · rintro ⟨p,hp,hc,he⟩
    exact ⟨p,⟨hp,(cyl_confines_iff hw hp).mpr hc⟩,he⟩
  rintro ⟨p,⟨hp,hc⟩,he⟩
  exact ⟨p,hp,(cyl_confines_iff hw hp).mp hc,he⟩

end TetrominoDeposition.Shells.Interior
