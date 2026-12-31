/-
Le Chen. The central request is increasing on every pair of proper codes. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Common.BandRead
public import TetrominoDeposition.Shells.Common.LevelProof
public import TetrominoDeposition.Shells.Interior.SpatialLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Insertion

def ask (u b y W : ℝ) (E : Set AxisZ) : Request :=
  ⟨strip b y W,(fun d => plant u d blank) ⁻¹' E⟩

variable {v x u b y W : ℝ} {E : Set AxisZ} {read : Reader} {X : AxisZ}

lemma ask_meas (he : MeasurableSet E) :
    MeasurableSet (ask u b y W E).event :=
  he.preimage ((plant_meas u).comp (measurable_id.prodMk measurable_const))

lemma ask_increasing (hv : 0 ≤ v) (hh : 0 < x)
    (he : Reads (Reaches v u b W x y) E) :
    ∀ d e, Proper (ask u b y W E).band d → Proper (ask u b y W E).band e →
    Extends d e → d ∈ (ask u b y W E).event → e ∈ (ask u b y W E).event := by
  intro d e hd he' hde h
  obtain ⟨hx,h₁⟩ := plant_spec (u := u) blank_regular hd (fun _ _ _ => blank_quiet _)
  obtain ⟨hy,h₂⟩ := plant_spec (u := u) blank_regular he' (fun _ _ _ => blank_quiet _)
  refine (he.2 _ hy).mpr (success_mono hx hy hv hh ?_ ((he.2 _ hx).mp h))
  intro t _ z _ ht
  rcases (h₁ t z).mp ht with hq|⟨hn,ha⟩
  · exact (blank_quiet _ _ hq).elim
  exact (h₂ t z).mpr (.inr ⟨hn,hde _ _ ha⟩)

def QuietEnds (u b : ℝ) (X : AxisZ) :=
  ∀ z, ¬ Launch X u z ∧ ¬ Launch X (u+b) z

lemma inside_open (hq : QuietEnds u b X) {t : ℝ} {z : Cell.Tag}
    (ht : t ∈ Icc u (u+b)) (hl : Launch X t z) : t ∈ Ioo u (u+b) :=
  ⟨lt_of_le_of_ne ht.1 fun he => (hq z).1 (he.symm ▸ hl),
    lt_of_le_of_ne ht.2 fun he => (hq z).2 (he ▸ hl)⟩

lemma ask_exact (hr : Extraction read) (hv : 0 ≤ v) (hh : 0 < x) (hb : 0 < b)
    (he : Reads (Reaches v u b W x y) E) (hx : RegularAxis X) (hq : QuietEnds u b X) :
    X ∈ SuccessAt read (ask u b y W E) (u,0) ↔ X ∈ E := by
  obtain ⟨hc,ht⟩ := copy_launch (u := u) (W := W) (y := y) hr hb hx
  change copyBand read u b y W X ∈ E ↔ X ∈ E
  rw [he.2 _ hc,he.2 _ hx]
  exact ⟨success_mono hc hx hv hh (fun t _ z _ h => ((ht t z).mp h).2.2),
    success_mono hx hc hv hh (fun t h z hz hl =>
      (ht t z).mpr ⟨inside_open hq h hl,hz,hl⟩)⟩

end TetrominoDeposition.Shells.Common
