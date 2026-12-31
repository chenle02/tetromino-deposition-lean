/-
Le Chen. Rotation invariance and moments at an independent launch count. Book, Chapters 1 and
17.
-/
module

public import TetrominoDeposition.Ring.Spatial
public import TetrominoDeposition.Cell.Products
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L]

/-- A count and the corresponding finite prefix suffice to read the profile. -/
lemma height_meas (L : ℕ) [NeZero L] :
    Measurable (fun p : ℕ × (ℕ → Letter L) => height p.2 p.1) := by
  refine measurable_from_prod_countable_right fun n => ?_
  let w := List.range n
  let f := fun z : ℕ → Letter L => fun i : Fin w.length => z w[i.val]
  have mf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply w[i.val]
  let g := fun u : Fin w.length → Letter L => run (List.ofFn u) 0
  change Measurable (fun z : ℕ → Letter L => run (w.map z) 0)
  simpa only [comp_def, g, f, List.ofFn_getElem_eq_map] using
    (measurable_of_countable g).comp mf

/-- Rotating an anchor leaves its law unchanged and preserves its mark. -/
lemma moveLetter_law (μ : Measure Mark) [IsProbabilityMeasure μ] (d : ZMod L) :
    HasLaw (moveLetter d) (letterLaw L μ) (letterLaw L μ) := by
  let f := fun x : ZMod L => x - d
  have mf : Measurable f := measurable_of_countable _
  have hu : (uniformOn univ).map f = uniformOn univ := by
    refine Measure.ext_of_singleton fun x => ?_
    have he : f ⁻¹' {x} = {x + d} := by
      ext y
      exact sub_eq_iff_eq_add
    rw [Measure.map_apply mf (measurableSet_singleton x), he, uniformOn_univ,
      uniformOn_univ, Measure.count_singleton, Measure.count_singleton]
  refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
  change ((uniformOn univ).prod μ).map (Prod.map f id) = (uniformOn univ).prod μ
  rw [← Measure.map_prod_map _ _ mf measurable_id, hu, Measure.map_id]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L} {T : Ω → ℕ}

omit [IsProbabilityMeasure μ] in
/-- All prefixes fit on one common event, including random prefixes. -/
lemma IID.fits_ae (h : IID P (letterLaw L μ) Z) (ha : Admissible L μ) :
    ∀ᵐ ω ∂P, ∀ n, Fits ((List.range n).map (Z ω)) := by
  have hall : ∀ᵐ ω ∂P, ∀ k, Landing.width (Z ω k).2 < L := by
    refine ae_all_iff.mpr fun k => ?_
    refine ((h.2.2 k).ae_iff (p := fun a => Landing.width a.2 < L)
      (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ?_)
    rintro ⟨x,g⟩ hg
    apply ha.2 g
    intro he
    exact hg (by rw [letterLaw, ← singleton_prod_singleton, Measure.prod_prod, he, mul_zero])
  filter_upwards [hall] with ω hw n a haw
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp haw
  exact hw k

variable [IsProbabilityMeasure P]

/-- The independent count is kept fixed when rotating the whole word. -/
lemma IID.move_count (h : IID P (letterLaw L μ) Z) (mt : Measurable T)
    (hi : IndepFun T Z P) (d : ZMod L) :
    IdentDistrib (fun ω => (T ω, fun k => moveLetter d (Z ω k)))
      (fun ω => (T ω, Z ω)) P P := by
  let f := fun z : ℕ → Letter L => fun k => moveLetter d (z k)
  have mm : Measurable (moveLetter d) := measurable_of_countable _
  have mf : Measurable f := Measurable.of_eval fun k => mm.comp (measurable_pi_apply k)
  have hd : IdentDistrib (f ∘ Z) Z P P := by
    refine Cell.independent_family (h.2.1.comp (fun _ => moveLetter d) (fun _ => mm))
      h.2.1 (fun _ => mm.comp h.1.eval) (fun _ => h.1.eval) ?_
    exact fun i => ((moveLetter_law μ d).comp (h.2.2 i)).map_eq.trans (h.2.2 i).map_eq.symm
  have ih : IndepFun T (f ∘ Z) P := hi.comp measurable_id mf
  change IdentDistrib (fun ω => (T ω, (f ∘ Z) ω)) (fun ω => (T ω, Z ω)) P P
  refine ⟨(mt.prodMk (mf.comp h.1)).aemeasurable, (mt.prodMk h.1).aemeasurable, ?_⟩
  rw [ih.map_prod_eq_prod_map_map mt.aemeasurable hd.aemeasurable_fst,
    hi.map_prod_eq_prod_map_map mt.aemeasurable h.1.aemeasurable, hd.map_eq]

/-- The same bound by four times the count handles both experiments. -/
theorem statistics_height (hw : WordDynamics L) (ha : Admissible L μ)
    (h : IID P (letterLaw L μ) Z) (mt : Measurable T) (hi : IndepFun T Z P)
    (ht : MemLp (fun ω => (T ω : ℝ)) 2 P) :
    Statistics P (fun ω => height (Z ω) (T ω)) := by
  have mh : Measurable (fun ω => height (Z ω) (T ω)) :=
    (height_meas L).comp (mt.prodMk h.1)
  have hf := h.fits_ae ha
  refine statistics_of_rotation mh (fun d => ?_) (fun x => ?_)
  · have hd : IdentDistrib (fun ω => height (fun k => moveLetter d (Z ω k)) (T ω))
        (fun ω => height (Z ω) (T ω)) P P :=
      (h.move_count mt hi d).comp (height_meas L)
    have he : (fun ω => height (fun k => moveLetter d (Z ω k)) (T ω)) =ᵐ[P]
        (rotate d ∘ fun ω => height (Z ω) (T ω)) := by
      filter_upwards [hf] with ω hω
      have e := (hw.2.2.2 _ (hω (T ω)) 0).2.2.2.2.1 d
      rw [List.map_map] at e
      exact e
    exact (IdentDistrib.of_ae_eq hd.aemeasurable_fst he).symm.trans hd
  · refine (ht.const_mul 4).mono' mh.eval.aestronglyMeasurable ?_
    filter_upwards [hf] with ω hω
    obtain ⟨hlo, hhi, _⟩ := hw.2.2.2 _ (hω (T ω)) 0
    have hn : 0 ≤ height (Z ω) (T ω) x := hlo x
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    simpa only [height, List.length_map, List.length_range] using hhi x

lemma statistics_fixed (hw : WordDynamics L) (ha : Admissible L μ)
    (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    Statistics P (fun ω => height (Z ω) n) :=
  statistics_height hw ha h (T := fun _ => n) measurable_const
    (indepFun_const_left n Z) (memLp_const (n : ℝ))

end TetrominoDeposition.Ring
