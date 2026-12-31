/-
Le Chen. P:sh-chord A4c. A clipped field ignores every disjoint sibling. Book, Chapters 14 and
20. Adapted from Cell/StripSiblingsCuts, StripSiblingsClip, StripSiblingsSection,
StripSiblingsRows and StripSiblingsDifference.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.ClosingTarget
public import TetrominoDeposition.Sh.Chord.MedianIteration.Readback
public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.ClipChange
public import TetrominoDeposition.Cell.CombineLaws
public import TetrominoDeposition.Cell.StripVisitsIndex

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList endsBy undoSlides clippedChild stripAverage stripAverage_meas
  film_test rowMean stripDiff throughStrip)
open MarkReplace (roll roll_mp)
open MarkReplace.Counting (refresh_commute FilmL centeredChild projectPiece keepOne keep_centered
  fixed_enclosed keep_after keep_before RecordModel refresh_fixed)

namespace Marked.Siblings

variable {n : ℕ} {i k : Fin n} {t s h l a b d : Time}

lemma apart (hne : i ≠ k) (t l : Time) :
    t + (i.val:Time)*l + l ≤ t + (k.val:Time)*l ∨
    t + (k.val:Time)*l + l ≤ t + (i.val:Time)*l := by
  have step {j m : Fin n} (h : j < m) :
      t + (j.val:Time)*l + l ≤ t + (m.val:Time)*l := by
    rw [add_assoc]
    exact add_le_add_right (StripVisits.endpoint (⟨j.val,h⟩ : Fin m.val) l) _
  exact (lt_or_gt_of_ne hne).imp step step

lemma commute (h : a+l ≤ b ∨ b+l ≤ a) (v u : SlideList) (f g p : Film) :
    refreshChild a l v (refreshChild b l u f p) g =
      refreshChild b l u (refreshChild a l v f g) p := by
  erw [refreshChild_eq, refreshChild_eq, refreshChild_eq, refreshChild_eq]
  rcases h with h|h
  · exact (refresh_commute h _ _ _ _).symm
  · exact refresh_commute h _ _ _ _

def unchanged (ρ : Measure Film) (X : Film → Film → Film) (D : Film → ℝ) : Prop :=
  ∀ᵐ p ∂ρ.prod ρ, D (X p.1 p.2) = D p.1

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {Φ : Catalogue → ℝ} {B : ℝ} {Z : Catalogue → ℝ} {v u : SlideList}
  {X : Film → Film → Film} {U V : Catalogue → ℝ} {W : ℕ}

lemma projected {ρ : Measure MarkReplace.Film} [IsProbabilityMeasure ρ]
    (hc : Inputs μ ρ MarkReplace.frames MarkReplace.labels)
    (hb : t ≤ b) (he : b+l ≤ t+(h+l+d)) (sep : t+h+l ≤ b ∨ b+l ≤ t+h)
    (X : FilmL ρ) (B : ℝ) :
    let Y := centeredChild hc t h l d B X
    projectPiece hc b l Y = Y := by
  intro Y
  have hy : keepOne hc t h l d Y = Y := keep_centered hc t h l d B X
  rcases sep with hs|hs
  · rw [← add_assoc,← add_assoc] at he
    apply fixed_enclosed hc hs he
    have h₀ := keep_after hc t h l d Y
    rwa [hy] at h₀
  · apply fixed_enclosed hc hb hs
    have h₀ := keep_before hc t h l d Y
    rwa [hy] at h₀

/-- Equality with the centered projection is only assumed almost everywhere.
Transport it separately along the first projection and the sibling refresh. -/
lemma clip (hc : Inputs μ ρ frames flags) (hΦ : MemLp (Φ ∘ tape) 2 ρ)
    (hs : h+l ≤ s) (hb : t ≤ b) (he : b+l ≤ t+s) (sep : t+h+l ≤ b ∨ b+l ≤ t+h)
    (u : SlideList) {Z : Catalogue → ℝ}
    (hz : ∀ᵐ f ∂ρ, Z (tape f) = clippedChild ρ tape Φ t s h l B (tape f)) :
    unchanged ρ (refreshChild b l u) (fun f => Z (tape f)) := by
  have := law_instance ρ
  obtain ⟨d,rfl⟩ := exists_add_of_le hs
  let X := hΦ.toLp _
  have hp : RecordModel ρ ρ id tape Φ X :=
    ⟨MeasurePreserving.id _, Eventually.of_forall fun _ => rfl, hΦ.coeFn_toLp⟩
  let Y : Lp ℝ 2 ρ := centeredChild hc t h l d B X
  have hy : ∀ᵐ f ∂ρ, Z (tape f) = Y f := by
    filter_upwards [hz,(hp.center hc t h l d B).value] with f hf hf'
    exact hf.trans hf'.symm
  have hw := (MeasurePreserving.id ρ).prod (winds_mp hc (undoSlides u))
  have hm := refresh_fixed hc (projected hc hb he sep X B)
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  unfold unchanged
  filter_upwards [hw.quasiMeasurePreserving.ae hm, hf.quasiMeasurePreserving.ae hy,
    (refreshChild_mp hc b l u).quasiMeasurePreserving.ae hy] with p h₁ h₂ h₃
  refine h₃.trans ?_
  change Y (refreshChild b l u p.1 p.2) = _
  rw [refreshChild_eq]
  exact h₁.trans h₂.symm

def insertFirst (X : Film → Film → Film) (p : (Film × Film) × Film) :=
  (X p.1.1 p.2,p.1.2)

lemma insertFirst_mp (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ) :
    MeasurePreserving (insertFirst X) ((ρ.prod ρ).prod ρ) (ρ.prod ρ) :=
  (hx.prod (MeasurePreserving.id ρ)).comp ((left_assoc ρ ρ ρ).comp
    (((MeasurePreserving.id ρ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc ρ ρ ρ)))

lemma sections (hc : Inputs μ ρ frames flags) (sep : a+l ≤ b ∨ b+l ≤ a)
    (hz : unchanged ρ (refreshChild b l u) (fun f => Z (tape f)))
    (v : SlideList) :
    ∀ᵐ p ∂ρ.prod ρ, ∀ᵐ g ∂ρ,
      Z (readChild a l v (refreshChild b l u p.1 p.2) (tape g)) =
        Z (readChild a l v p.1 (tape g)) := by
  have hh := (insertFirst_mp (refreshChild_mp hc a l v)).quasiMeasurePreserving.ae hz
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with p hp
  filter_upwards [hp] with g hg
  rw [← refreshChild_tape, ← refreshChild_tape,commute sep]
  exact hg

lemma translate (hc : Inputs μ ρ frames flags) (W L : ℕ)
    (he : ∀ᵐ g ∂ρ, U (tape g) = V (tape g)) :
    ∀ᵐ g ∂ρ, stripAverage W L U (tape g) = stripAverage W L V (tape g) := by
  have := law_instance ρ
  have h : ∀ᵐ g ∂ρ, ∀ j : ℤ, U (tape (roll j g)) = V (tape (roll j g)) :=
    ae_all_iff.mpr fun j => (roll_mp hc j).quasiMeasurePreserving.ae he
  filter_upwards [h] with g hg
  unfold stripAverage
  congr 1
  exact Finset.sum_congr rfl fun j _ => hg (-(j*(W:ℤ)))

lemma means (hc : Inputs μ ρ frames flags)
    (hu : Measurable U) (hv : Measurable V)
    (he : ∀ᵐ g ∂ρ, U (tape g) = V (tape g)) (S : Set ℤ) :
    ∀ᵐ g ∂ρ, rowMean (ρ.map tape) S U (tape g) = rowMean (ρ.map tape) S V (tape g) := by
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas,rfl⟩
  have h := (splice_mp hc S).quasiMeasurePreserving.ae he
  filter_upwards [Measure.ae_ae_of_ae_prod h] with g hg
  rw [row_pull ht S hu,row_pull ht S hv]
  apply integral_congr_ae
  filter_upwards [hg] with h hh
  rw [← spliceRows_tape S (g,h)]
  exact hh

lemma diff_eq (hc : Inputs μ ρ frames flags) (W L : ℕ) (i : ℤ)
    (hu : Measurable U) (hv : Measurable V)
    (he : ∀ᵐ g ∂ρ, U (tape g) = V (tape g)) :
    ∀ᵐ g ∂ρ, stripDiff (ρ.map tape) W (stripAverage W L U) i (tape g) =
      stripDiff (ρ.map tape) W (stripAverage W L V) i (tape g) := by
  have h := means hc (stripAverage_meas W L hu) (stripAverage_meas W L hv)
    (translate hc W L he)
  filter_upwards [h (throughStrip W i), h (throughStrip W (i-1))] with g h₁ h₂
  exact congrArg₂ (· - ·) h₁ h₂

/-- Insert a fresh copy of the child while comparing two exteriors. Readback
turns equality of the translated sections into equality of film differences. -/
lemma sibling (hc : Inputs μ ρ frames flags) (sep : a+l ≤ b ∨ b+l ≤ a)
    (hv : endsBy v l) (hW : 0 < W) (hB : 0 ≤ B) (hm : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B)
    (hz : unchanged ρ (refreshChild b l u) (fun f => Z (tape f)))
    (L : ℕ) (i : ℤ) :
    unchanged ρ (refreshChild b l u) (filmDiff ρ a l v W L Z i) := by
  let D := filmDiff ρ a l v W L Z i
  let X := refreshChild a l v
  let Y := refreshChild b l u
  have hX := insertFirst_mp (refreshChild_mp hc a l v)
  have hY := refreshChild_mp hc b l u
  obtain ⟨hd,he,_⟩ := (stripReadback a l v hv μ ρ hc W L B Z hW hB hm hb).2.2 i
  have ht : MeasurableSet {p : Film × Film | D (Y p.1 p.2) = D p.1} :=
    measurableSet_eq_fun (hd.comp hY.measurable) (hd.comp measurable_fst)
  refine film_test hX ht ?_
  apply (Measure.ae_prod_iff_ae_ae (ht.preimage hX.measurable)).mpr
  filter_upwards [sections hc sep hz v] with p hp
  have hU (f : Film) : Measurable (Z ∘ readChild a l v f) :=
    hm.comp (readChild_meas a l v f)
  filter_upwards [diff_eq hc W L i (hU (Y p.1 p.2)) (hU p.1) hp] with g hg
  change D (refreshChild b l u (refreshChild a l v p.1 g) p.2) = D (X p.1 g)
  rw [← commute sep]
  exact (he (Y p.1 p.2) g).trans (hg.trans (he p.1 g).symm)

end Marked.Siblings

end TetrominoDeposition.Sh.Link
