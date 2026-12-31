/-
Le Chen. L:jar-gap, the clock law in a box: proof of `JarPairedWords`. Book, Chapter 13. At each
length the permutation of `jar_reassignment` carries the word. Then sum over the length.
-/
module

public import TetrominoDeposition.EveryJar.ClockLabels
public import TetrominoDeposition.EveryJar.ClockCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.EveryJar

open Graphical Cell

universe v

namespace Clock

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The first m labels, the last one first. -/
def jarBack (m : ℕ) (x : ℕ → JarLabel L) : Fin m → JarLabel L := fun i => x i.rev.val

omit [NeZero L] in
lemma jarBack_list (m : ℕ) (x : ℕ → JarLabel L) :
    List.ofFn (jarBack m x) = ((List.range m).map x).reverse := by
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  simp [List.getElem_reverse, jarBack, Fin.rev, Nat.sub_sub, Nat.add_comm]

omit [NeZero L] in
lemma jarBack_meas (m : ℕ) : Measurable (jarBack (L := L) m) :=
  Measurable.of_eval fun i => measurable_pi_apply i.rev.val

/-- A function of the word at the length q.1. -/
def jarValue (f : List (JarLabel L) → ℝ) (q : ℕ × (ℕ → JarLabel L)) : ℝ :=
  f ((List.range q.1).map q.2).reverse

lemma jarValue_meas (f : List (JarLabel L) → ℝ) : Measurable (jarValue f) := by
  refine measurable_from_prod_countable_right fun m => ?_
  let g := fun v : Fin m → JarLabel L => f (List.ofFn v)
  simpa only [g, comp_def, jarBack_list, jarValue] using
    (measurable_of_countable g).comp (jarBack_meas m)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- At a fixed length the word is a product word. -/
lemma jarValue_section {X : Ω → ℕ → JarLabel L} (hx : Ring.IID P (jarLabelLaw L μ) X)
    (m : ℕ) (f : List (JarLabel L) → ℝ) :
    (P.map X).map (fun x => jarValue f (m, x)) =
      (Measure.pi fun _ : Fin m => jarLabelLaw L μ).map (fun v => f (List.ofFn v)) := by
  let g := fun v : Fin m → JarLabel L => f (List.ofFn v)
  have q : (fun x => jarValue f (m, x)) = g ∘ jarBack m := by
    funext x
    simp only [g, comp_apply, jarBack_list, jarValue]
  have hi : iIndepFun (fun j : Fin m => fun ω => X ω j.rev.val) P :=
    hx.2.1.precomp (g := fun j : Fin m => j.rev.val)
      (Fin.val_injective.comp Fin.rev_involutive.injective)
  have hb : HasLaw (jarBack m ∘ X) (Measure.pi fun _ : Fin m => jarLabelLaw L μ) P :=
    hi.hasLaw_pi (fun j => hx.2.2 j.rev.val)
  rw [q, ← Measure.map_map (measurable_of_countable g) (jarBack_meas m),
    Measure.map_map (jarBack_meas m) hx.1, hb.map_eq]

end Clock

open Clock

/-- **L:jar-gap, the clock law in a box.** -/
theorem jar_paired_words : JarPairedWords.{v} := by
  intro d L _ t s μ _ Ω _ P _ N B h F
  obtain ⟨mk', hx, hi, -⟩ := (jar_word_law d L).2 μ Ω P N B h
  let K := fun ω => jarCount d L (N ω) t
  let X := fun ω => jarLabels d L (N ω) (B ω)
  have mk : Measurable K := mk'.eval
  have mx : Measurable X := hx.1
  have hKX : IndepFun K X P := hi.comp (measurable_pi_apply t) measurable_id
  let f := fun w : List (JarLabel L) => F (jarBoxWord d L s (w.map (jarDecode d)))
  let g := fun w : List (JarLabel L) => F (w.map (jarLocate d))
  have mp : Measurable (fun ω => (K ω, X ω)) := mk.prodMk mx
  have q : P.map (fun ω => (K ω, X ω)) = (P.map K).prod (P.map X) :=
    hKX.map_prod_eq_prod_map_map mk.aemeasurable mx.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance
  refine ⟨((jarValue_meas f).comp mp).aemeasurable, ((jarValue_meas g).comp mp).aemeasurable, ?_⟩
  change P.map (jarValue f ∘ fun ω => (K ω, X ω)) = P.map (jarValue g ∘ fun ω => (K ω, X ω))
  rw [← Measure.map_map (jarValue_meas f) mp, ← Measure.map_map (jarValue_meas g) mp, q]
  refine map_by_sections (jarValue_meas f) (jarValue_meas g) fun m => ?_
  obtain ⟨π, hs, hp⟩ := (jar_reassignment L d s).2 m
  let e := fun x : Fin m → JarLabel L => g (List.ofFn x)
  rw [jarValue_section hx, jarValue_section hx]
  have r : (fun x : Fin m → JarLabel L => f (List.ofFn x)) = e ∘ π := by
    funext x
    simp only [e, f, g, comp_apply, (hs x).1]
  rw [r, ← Measure.map_map (measurable_of_countable e) (hp μ).measurable, (hp μ).map_eq]

end TetrominoDeposition.EveryJar
