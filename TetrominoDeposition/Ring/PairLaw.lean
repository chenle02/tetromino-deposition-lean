/-
Le Chen. Independent marks in chronological order on the ring. Book, Chapters 4 and 17.
-/
module

public import TetrominoDeposition.Ring.CountLaw
public import TetrominoDeposition.Cell.JointRows
public import Mathlib.MeasureTheory.Group.Arithmetic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {E : Type} [MeasurableSpace E] {ν : Measure E} {Z : Ω → ℕ → E}

lemma IID.prefix_law (h : IID P ν Z) (n : ℕ) :
    HasLaw (fun ω (j : Fin n) => Z ω j.val) (Measure.pi fun _ : Fin n => ν) P := by
  have hi : iIndepFun (fun j : Fin n => fun ω => Z ω j.val) P :=
    h.2.1.precomp Fin.val_injective
  exact hi.hasLaw_pi (fun j => h.2.2 j.val)

/-- A prefix and an independent count. The case of a zero count mass
is included, and the prefix of length zero has the empty product law. -/
lemma IID.prefix_joint [Countable E] [MeasurableSingletonClass E]
    (h : IID P ν Z) {T : Ω → ℕ} {Q : Measure ℕ}
    (hi : IndepFun T Z P) (ht : HasLaw T Q P) (n : ℕ) (D : Set (Fin n → E)) :
    P {ω | T ω = n ∧ (fun j : Fin n => Z ω j.val) ∈ D} =
      Q {n} * (Measure.pi fun _ : Fin n => ν) D := by
  let f := fun z : ℕ → E => fun j : Fin n => z j.val
  have mf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hd := (Set.to_countable D).measurableSet
  have hw : HasLaw (f ∘ Z) (Measure.pi fun _ : Fin n => ν) P := h.prefix_law n
  have e₁ : P (T ⁻¹' {n}) = Q {n} := by
    rw [← Measure.map_apply_of_aemeasurable ht.aemeasurable (measurableSet_singleton n),
      ht.map_eq]
  have e₂ : P ((f ∘ Z) ⁻¹' D) = (Measure.pi fun _ : Fin n => ν) D := by
    rw [← Measure.map_apply_of_aemeasurable hw.aemeasurable hd, hw.map_eq]
  exact ((hi.comp measurable_id mf).measure_inter_preimage_eq_mul {n} D
    (measurableSet_singleton n) hd).trans (congrArg₂ (· * ·) e₁ e₂)

variable [IsProbabilityMeasure P]

/-- An independent third observation may be attached to the second one. -/
private lemma attach_independent {F G H : Type*}
    [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace H]
    {X : Ω → F} {Y : Ω → G} {W : Ω → H}
    (mx : Measurable X) (my : Measurable Y) (mw : Measurable W)
    (hxy : IndepFun X Y P) (hxyw : IndepFun (fun ω => (X ω,Y ω)) W P) :
    IndepFun X (fun ω => (Y ω,W ω)) P := by
  have hx := hasLaw_map (mx.aemeasurable (μ := P))
  have hy := hasLaw_map (my.aemeasurable (μ := P))
  have hw := hasLaw_map (mw.aemeasurable (μ := P))
  have hyw : IndepFun Y W P := hxyw.comp measurable_snd measurable_id
  refine (indepFun_iff_hasLaw_prodMk_prod hx (hyw.hasLaw_prod hy hw)).mpr ?_
  exact (measurePreserving_prodAssoc (P.map X) (P.map Y) (P.map W)).hasLaw.comp
    (hxyw.hasLaw_prod (hxy.hasLaw_prod hx hy) hw)

variable {L : ℕ} [NeZero L] {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

/-- Row zero supplies an independent mark for every entry of the anchor stream.
All count observations, including the entire count path, remain independent. -/
lemma pair_law {A : SiteCounts L → ℕ → ZMod L}
    (h : Inputs μ P N B) (ma : Measurable A)
    (ha : IID P (uniformOn univ) (A ∘ (sites L ∘ N)))
    (hka : IndepFun (total ∘ (sites L ∘ N)) (A ∘ (sites L ∘ N)) P)
    (mk : Measurable (total ∘ (sites L ∘ N)))
    (hk : ∀ t : Time, HasLaw (fun ω => total (sites L (N ω)) t) (poissonMeasure (L*t)) P) :
    let C := sites L ∘ N
    let K := total ∘ C
    let Z := fun ω k => (A (C ω) k, B ω (0,k))
    IID P (letterLaw L μ) Z ∧ IndepFun K Z P ∧
      ∀ (t : Time) (n : ℕ) (D : Set (Fin n → Letter L)),
        P {ω | K ω t = n ∧ (fun j : Fin n => Z ω j.val) ∈ D} =
          poissonMeasure (L*t) {n} * (Measure.pi fun _ : Fin n => letterLaw L μ) D := by
  let C := sites L ∘ N
  let K := total ∘ C
  let X := A ∘ C
  let row := fun b : Marks => fun k : ℕ => b (0,k)
  let Y := row ∘ B
  let W := fun ω k => (X ω k,Y ω k)
  have ms := sites_meas L
  have mt := total_meas L
  have mr : Measurable row := Measurable.of_eval fun k => measurable_pi_apply (0,k)
  have my : Measurable Y := mr.comp h.2.1
  have iy : iIndepFun (fun k ω => Y ω k) P :=
    h.2.2.2.1.precomp (g := fun k : ℕ => ((0 : ℤ),k)) (fun _ _ e => congrArg Prod.snd e)
  have hx : IndepFun X Y P := h.2.2.1.comp (ma.comp ms) mr
  have hw : IID P (letterLaw L μ) W := by
    refine ⟨Measurable.of_eval fun k => ha.1.eval.prodMk my.eval,
      Cell.join_rows ha.1 my ha.2.1 iy hx, fun k => ?_⟩
    have e : IndepFun (fun ω => X ω k) (fun ω => Y ω k) P :=
      hx.comp (measurable_pi_apply k) (measurable_pi_apply k)
    exact e.hasLaw_prod (ha.2.2 k) (h.2.2.2.2 (0,k))
  have hh : IndepFun (fun ω => (K ω,X ω)) Y P :=
    h.2.2.1.comp ((mt.prodMk ma).comp ms) mr
  have ih : IndepFun K (fun ω => (X ω,Y ω)) P :=
    attach_independent mk ha.1 my hka hh
  have mp : Measurable (fun xy : (ℕ → ZMod L) × (ℕ → Mark) =>
      fun k => (xy.1 k,xy.2 k)) :=
    Measurable.of_eval fun _ => measurable_fst.eval.prodMk measurable_snd.eval
  have hi : IndepFun K W P := ih.comp measurable_id mp
  exact ⟨hw,hi,fun t => hw.prefix_joint (hi.comp (measurable_pi_apply t) measurable_id) (hk t)⟩

end TetrominoDeposition.Ring
