/-
Le Chen. The finite open-band record and its ordinary realization. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PointProof
public import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Insertion

def strip (b y W : ℝ) : Band := ⟨b,(Diameter.site_finite y W).toFinset⟩

lemma strip_sites (b y W : ℝ) :
    ((strip b y W).sites : Set ℤ) = siteWindow y W := Set.Finite.coe_toFinset _

def localCode (read : Reader) (u b y W : ℝ) := read (strip b y W) (u,0)

def copyBand (read : Reader) (u b y W : ℝ) (X : AxisZ) :=
  plant u (localCode read u b y W X) blank

variable {read : Reader} {u b y W : ℝ} {X : AxisZ}

lemma local_meas (hr : Extraction read) (hb : 0 < b) :
    Measurable (localCode read u b y W) :=
  (hr (strip b y W) hb).1.comp (measurable_const.prodMk measurable_id)

lemma local_proper (hr : Extraction read) (hb : 0 < b) (hx : RegularAxis X) :
    Proper (strip b y W) (localCode read u b y W X) :=
  ((hr (strip b y W) hb).2 (u,0) X hx).1

lemma local_added (hr : Extraction read) (hb : 0 < b) (hx : RegularAxis X)
    (t : ℝ) (z : Cell.Tag) :
    Added (u,0) (localCode read u b y W X) t z ↔
      t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W ∧ Launch X t z := by
  simp only [Added,localCode,sub_zero]
  rw [((hr (strip b y W) hb).2 (u,0) X hx).2.1]
  simp only [strip,Set.Finite.mem_toFinset,zero_add,mem_Ioo,sub_pos,sub_lt_iff_lt_add,
    show u + (t-u) = t by abel,add_comm b u]

lemma copy_meas (hr : Extraction read) (hb : 0 < b) :
    Measurable (copyBand read u b y W) :=
  (plant_meas u).comp ((local_meas hr hb).prodMk measurable_const)

lemma copy_launch (hr : Extraction read) (hb : 0 < b) (hx : RegularAxis X) :
    RegularAxis (copyBand read u b y W X) ∧
    ∀ t z, Launch (copyBand read u b y W X) t z ↔
      t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W ∧ Launch X t z := by
  obtain ⟨hh,he⟩ := plant_spec (u := u) blank_regular
    (local_proper (u := u) (W := W) (y := y) hr hb hx) (fun _ _ _ => blank_quiet _)
  refine ⟨hh,fun t z => ?_⟩
  rw [copyBand,he,local_added hr hb hx,or_iff_right (blank_quiet t z)]
  exact and_iff_right_of_imp (fun ht hzero => Selected.zero_quiet X z (hzero ▸ ht.2.2))

lemma local_agree (hr : Extraction read) (hb : 0 < b) :
    (Diameter.Region.mk u (u+b) (siteWindow y W)).Local (localCode read u b y W) := by
  intro X Y hx hy he
  apply proper_ext (local_proper hr hb hx) (local_proper hr hb hy)
  intro t z
  rw [localCode,((hr (strip b y W) hb).2 (u,0) X hx).2.1,
    ((hr (strip b y W) hb).2 (u,0) Y hy).2.1]
  refine and_congr_right fun ht => and_congr_right fun hz => ?_
  simp only [zero_add]
  exact he _ ⟨le_add_of_nonneg_right ht.1.le,add_le_add le_rfl ht.2.le⟩ _
    ((strip_sites b y W) ▸ (show z.1 ∈ ((strip b y W).sites : Set ℤ) from hz))

end TetrominoDeposition.Shells.Common
