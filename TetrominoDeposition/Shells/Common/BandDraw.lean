/-
Le Chen. Reconstruct the local input and add the actual draw. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.BandMass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Insertion

def restrictedDraw (read : Reader) (k : Request → Rule) (u b y W : ℝ) (E : Set AxisZ)
    (w : AxisZ × Seeds Unit) :=
  let d := draw read k (single (ask u b y W E)) (source u) w.1 w.2 ()
  plant u d (copyBand read u b y (3*W) w.1)

variable {read : Reader} {k : Request → Rule} {u b y W r : ℝ} {E H : Set AxisZ}

lemma restricted_meas (hr : Extraction read) (hb : 0 < b)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ} {μ : Measure AxisZ}
    (hf : FiniteChanges P f μ read k (single (ask u b y W E))) :
    Measurable (restrictedDraw read k u b y W E) := by
  have hd : Measurable (fun w : AxisZ × Seeds Unit =>
      draw read k (single (ask u b y W E)) (source u) w.1 w.2 ()) :=
    (hf.1.1.comp (measurable_prodMk_left (x := source u))).eval (a := ())
  exact (plant_meas u).comp (hd.prodMk ((copy_meas hr hb).comp measurable_fst))

lemma restricted_local (hr : Extraction read) (hb : 0 < b) (ht : b ≤ r/2)
    (hw : 4 ≤ W) (s : Seeds Unit) :
    (box u y r W).Local (fun X => restrictedDraw read k u b y W E (X,s)) := by
  intro X Y hx hy he
  have hc {w : ℝ} (hl : w ≤ 4*W) :
      localCode read u b y w X = localCode read u b y w Y := by
    refine local_agree hr hb X Y hx hy (fun t h z hz => he t ?_ z (le_trans hz hl))
    exact ⟨h.1,h.2.trans (add_le_add le_rfl (by linarith only [hb,ht]))⟩
  change plant u ((k (ask u b y W E)).sample (localCode read u b y W X) (s ()))
    (copyBand read u b y (3*W) X) = plant u
    ((k (ask u b y W E)).sample (localCode read u b y W Y) (s ()))
    (copyBand read u b y (3*W) Y)
  rw [copyBand,copyBand,hc (show W ≤ 4*W by linarith),
    hc (show 3*W ≤ 4*W by linarith)]

lemma restricted_exact (hr : Extraction read) (hb : 0 < b)
    (hH : (Diameter.Region.mk u (u+b) (siteWindow y (3*W))).Local (fun X => X ∈ H))
    {X : AxisZ} {s : Seeds Unit}
    (hc : Correct read (single (ask u b y W E)) (source u) Finset.univ X
      (draw read k (single (ask u b y W E)) (source u) X s)) :
    restrictedDraw read k u b y W E (X,s) ∈ H ↔
      changed read k (single (ask u b y W E)) (source u) Finset.univ (X,s) ∈ H := by
  let d := draw read k (single (ask u b y W E)) (source u) X s
  obtain ⟨hx,hy,hq,_,hf,ha,hu,_⟩ := hc
  obtain ⟨hx',he⟩ := copy_launch (u := u) (W := 3*W) (y := y) hr hb hx
  have hnew (t z) (h : Added (u,0) (d ()) t z) := ha () (Finset.mem_univ _) t z h
  have hquiet (t z) (h : Added (u,0) (d ()) t z) (w) :
      ¬ Launch (copyBand read u b y (3*W) X) t w :=
    fun hh => (hnew t z h).2.2.1 w (((he t w).mp hh).2.2)
  obtain ⟨hplant,hpl⟩ := plant_spec hx' (hf ()).1 hquiet
  apply Iff.of_eq (hH _ _ hplant hy ?_)
  intro t ht z hz
  rw [hpl,he,hu]
  constructor
  · rintro (h|h)
    · exact .inl h.2.2
    · exact .inr ⟨(),Finset.mem_univ _,h.2⟩
  · rintro (h|⟨i,_,hi⟩)
    · exact .inl ⟨inside_open (hq ()) ht h,hz,h⟩
    · cases i
      exact .inr ⟨(hnew t z hi).1,hi⟩

end TetrominoDeposition.Shells.Common
