/-
Le Chen. Joins, stage J1: coins on a product space and spatial covariance of routes. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Ring.Join.Target
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.Join

open Graphical

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q] {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}

/-- Marked clocks pulled back along a measure-preserving map, e.g. the first
coordinate of the product with independent coins. -/
lemma pull_marked (h : MarkedClocks α P N M) {q : S → Ω} (hq : MeasurePreserving q Q P) :
    MarkedClocks α Q (N ∘ q) (M ∘ q) := by
  obtain ⟨⟨mn,hp,hi,hj,hl⟩,mb,hb,hu,hv⟩ := h
  refine ⟨⟨mn.comp hq.measurable,hq.quasiMeasurePreserving.ae hp,
    pull_indep hq (fun _ => mn.eval) hi,?_,?_⟩,mb.comp hq.measurable,?_,
    pull_indep hq (fun _ => mb.eval) hu,fun i => (hv i).comp hq.hasLaw⟩
  · intro i k d hd
    exact pull_indep hq (fun _ => mn.eval.eval.sub mn.eval.eval) (hj i k d hd)
  · exact fun i s t hst => (hl i s t hst).comp hq.hasLaw
  · apply (indepFun_iff_map_prod_eq_prod_map_map (mn.comp hq.measurable).aemeasurable
      (mb.comp hq.measurable).aemeasurable).mpr
    change Q.map ((fun ω => (N ω,M ω)) ∘ q) = _
    rw [← Measure.map_map (mn.prodMk mb) hq.measurable,← Measure.map_map mn hq.measurable,
      ← Measure.map_map mb hq.measurable,hq.map_eq]
    exact hb.map_prod_eq_prod_map_map mn.aemeasurable mb.aemeasurable

variable {n : Counts} {b : Marks} {s : Time}

/-- A route in the record shifted by d is the original route moved by d. -/
lemma route_shift (d : ℤ) {x : ℤ} {w : Set Time} {cs : List ℤ} {y q : ℤ}
    (h : Route (shift d n) (shiftMarks d b) s x w cs y q) : Route n b s (x+d) w cs (y+d) q := by
  induction h with
  | @stop x w none =>
    refine Route.stop fun u hu hc => none u hu ?_
    obtain ⟨a, g, hf, hm⟩ := hc
    refine ⟨a - d, g, by simpa [fires, ring, shift, shiftMarks] using hf, ?_⟩
    rwa [show x - (a - d) = x + d - a by ring]
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
    have e : a + c + d = (a + d) + c := by ring
    rw [e] at ih
    have fire' : fires n b (a + d) u g := by
      unfold fires ring at fire ⊢
      exact fire
    have hit' : x + d - (a + d) ∈ footprint g := by rwa [show x + d - (a + d) = x - a by ring]
    have hw : x - a = x + d - (a + d) := by ring
    rw [hw]
    refine Route.step hu fire' hit' ?_ read ih
    intro v hv hc
    obtain ⟨a', g', hf, hm⟩ := hc
    refine last v hv ⟨a' - d, g', by simpa [fires, ring, shift, shiftMarks] using hf, ?_⟩
    rwa [show x - (a' - d) = x + d - a' by ring]

/-- Restarting at c and cutting after l reads only the record up to c + l: the
interval (c, c+l] of the restarted record is a function of the cut at c + l. -/
lemma cut_resume {c l a : Time} (h : c + l = a) (z : Cell.Catalogue) :
    Cell.atCut l (Cell.resumeAt c (Cell.atCut a z)) = Cell.atCut l (Cell.resumeAt c z) := by
  obtain ⟨n, b⟩ := z
  have hm : ∀ t : Time, min (c + min t l) a = c + min t l := fun t =>
    min_eq_left (h ▸ add_le_add_right (min_le_right t l) c)
  have hc : min c a = c := min_eq_left (h ▸ le_self_add)
  simp only [Cell.atCut, Cell.resumeAt, stopped]
  refine Prod.ext ?_ ?_
  · funext i t
    simp only [hm, hc]
  · funext p
    simp only [hc, h, min_self]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The record seen from the site d: the catalogue of `Cell.shifted_inputs`. -/
def shiftCat (d : ℤ) (z : Cell.Catalogue) : Cell.Catalogue := (shift d z.1, shiftMarks d z.2)

lemma shiftCat_meas (d : ℤ) : Measurable (shiftCat d) :=
  (Measurable.of_eval fun i => measurable_pi_apply (i+d)).comp measurable_fst |>.prodMk
    ((Measurable.of_eval fun (p : ℤ × ℕ) => measurable_pi_apply (p.1+d, p.2)).comp measurable_snd)

lemma shiftCat_cut (d : ℤ) (a : Time) (z : Cell.Catalogue) :
    shiftCat d (Cell.atCut a z) = Cell.atCut a (shiftCat d z) := rfl

lemma shiftCat_resume (d : ℤ) (a : Time) (z : Cell.Catalogue) :
    shiftCat d (Cell.resumeAt a z) = Cell.resumeAt a (shiftCat d z) := rfl

/-- The choice on the interval (c, c+l], read from the site d with coin θ, is a
function of the record cut at c + l. -/
lemma interval_reads_cut {F : Cell.Catalogue × ℝ → ℤ × ℤ} {c l a : Time}
    (hF : ∀ x x' θ, Cell.atCut l x = Cell.atCut l x' → F (x, θ) = F (x', θ))
    (h : c + l = a) (d : ℤ) (z : Cell.Catalogue) (θ : ℝ) :
    F (Cell.resumeAt c (shiftCat d (Cell.atCut a z)), θ) =
      F (Cell.resumeAt c (shiftCat d z), θ) :=
  hF _ _ _ (by rw [shiftCat_cut]; exact cut_resume h _)

end TetrominoDeposition.Ring.Join
