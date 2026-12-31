/-
T:sh-order, P:sh-chord (Chapter 20), K3. A measurable way to reconstruct the used marks, Chapter 4.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Sh.Mirror.Jumps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

open scoped Topology

/-- Observe both sides of a unit increase using the fixed countable dense set.
For an unused index the fallback value in tape has no effect. -/
def seen (c : Split) (p : ℤ × ℕ) (g : Mark) : Prop :=
  ∃ i j, total c p.1 (CountingPath.d i) = p.2 ∧ total c p.1 (CountingPath.d j) = p.2 + 1 ∧
    c p.1 g (CountingPath.d i) < c p.1 g (CountingPath.d j)

def tape (c : Split) : Marks :=
  fun p => Graphical.pick (seen c p) id (19, false)

lemma tape_meas : Measurable tape := by
  refine Measurable.of_eval fun p => measurable_pick (p := fun c => seen c p)
    (f := fun _ => id) (a := fun _ => (19,false)) ?_ (fun _ => measurable_const) measurable_const
  intro g
  unfold seen
  refine test_exists fun i => test_exists fun j => ?_
  have m (k : ℕ) : Measurable (fun c => total c p.1 (CountingPath.d k)) := total_meas.eval.eval
  have v (k : ℕ) : Measurable (fun c : Split => c p.1 g (CountingPath.d k)) :=
    measurable_id.eval.eval.eval
  exact ((m i) (measurableSet_singleton _)).inter
    (((m j) (measurableSet_singleton _)).inter (measurableSet_lt (v i) (v j)))

variable {c : Split} {a : ℤ} {g : Mark} {s t : Time}

lemma coord_le (hc : paths c) (h : total c a s ≤ total c a t) (g : Mark) :
    c a g s ≤ c a g t := by
  rcases le_total s t with hst | hts
  · exact (hc a g).2.1 hst
  by_contra! hgt
  exact h.not_gt (Finset.sum_lt_sum (fun e _ => (hc a e).2.1 hts)
    ⟨g, Finset.mem_univ _, hgt⟩)

lemma coord_eq (hc : paths c) (h : total c a s = total c a t) (g : Mark) :
    c a g s = c a g t := (coord_le hc h.le g).antisymm (coord_le hc h.ge g)

lemma jump_ring (hc : paths c) (hj : jumps (c a g) t) : ring (total c) a t := by
  refine (ring_iff (hc.total a).2.1).mpr ⟨hj.1, fun u hu => ?_⟩
  exact lt_of_not_ge fun h => (hj.2 u hu).not_ge (coord_le hc h g)

/-- On either side of a real jump there is a dense-set time on the
corresponding plateau. No evaluation at a random time is needed. -/
lemma samples {n : Counts} (hn : regular n) (hr : ring n a t) :
    (∃ i, CountingPath.d i < t ∧ n a (CountingPath.d i) = leftLim (n a) t) ∧
    ∃ j, n a (CountingPath.d j) = n a t := by
  have he := (hn a).2.1.tendsto_leftLim t
  have hf : Tendsto (n a) (𝓝[>] t) (𝓝 (n a t)) := (hn a).2.2.1.isRightContinuous t
  rw [nhds_discrete, tendsto_pure] at he hf
  obtain ⟨l, hl, h₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hr.1).mp he
  obtain ⟨u, hu, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf
  obtain ⟨i, hi, hi'⟩ := CountingPath.sample_between (show l < t from hl)
  obtain ⟨j, hj, hj'⟩ := CountingPath.sample_between (show t < u from hu)
  exact ⟨⟨i, hi', h₁ ⟨hi,hi'⟩⟩, j, h₂ ⟨hj,hj'⟩⟩

lemma seen_iff (hc : paths c) (hn : regular (total c)) (hr : ring (total c) a t) :
    seen c (a, leftLim (total c a) t) g ↔ jumps (c a g) t := by
  have step := ((hn a).2.2.2.2 t hr).1
  constructor
  · rintro ⟨i, j, hi, hj, h⟩
    refine ⟨hr.1, fun u hu => ?_⟩
    have le := coord_le hc (((hn a).2.1.le_leftLim hu).trans_eq hi.symm) g
    exact (le.trans_lt h).trans_eq (coord_eq hc (hj.trans step.symm) g)
  · intro hj
    obtain ⟨⟨i, hi, he⟩, j, hf⟩ := samples hn hr
    exact ⟨i, j, he, hf.trans step, (hj.2 _ hi).trans_eq (coord_eq hc hf.symm g)⟩

lemma one_jump (hc : paths c) (hn : regular (total c)) (hr : ring (total c) a t) :
    ∃ g, uniqueAt (fun e => jumps (c a e) t) g := by
  obtain ⟨⟨i, hi, he⟩, _⟩ := samples hn hr
  have step : total c a t = total c a (CountingPath.d i) + 1 := by
    rw [he, ((hn a).2.2.2.2 t hr).1]
  have inc : ∃ g, c a g (CountingPath.d i) < c a g t := by
    by_contra! h
    have le : total c a t ≤ total c a (CountingPath.d i) := Finset.sum_le_sum fun e _ => h e
    omega
  obtain ⟨g, hg⟩ := inc
  refine ⟨g, ⟨hr.1, fun u hu =>
    (coord_le hc (((hn a).2.1.le_leftLim hu).trans_eq he.symm) g).trans_lt hg⟩, ?_⟩
  intro e hj
  by_contra hne
  have hle (j : Mark) (_ : j ∈ Finset.univ) : c a j (CountingPath.d i) + unitVec g j ≤ c a j t := by
    by_cases heq : g = j
    · subst j
      simpa [unitVec] using (Nat.succ_le_of_lt hg)
    simpa [unitVec, heq] using (hc a j).2.1 hi.le
  have hlt := Finset.sum_lt_sum hle ⟨e, Finset.mem_univ _, by
    simpa [unitVec, Ne.symm hne] using hj.2 _ hi⟩
  rw [Finset.sum_add_distrib, show ∑ j, unitVec g j = 1 by simp [unitVec]] at hlt
  exact (not_lt_of_ge step.le) hlt

/-- Exact recovery on all ring times simultaneously. -/
lemma tape_fires (hc : paths c) (hn : regular (total c)) :
    fires (total c) (tape c) a t g ↔ jumps (c a g) t := by
  by_cases hr : ring (total c) a t
  · obtain ⟨e, he, hu⟩ := one_jump hc hn hr
    have ht : tape c (a, leftLim (total c a) t) = e :=
      Graphical.pick_eq id _ ⟨(seen_iff hc hn hr).mpr he,
        fun j hj => hu j ((seen_iff hc hn hr).mp hj)⟩
    exact ⟨fun h => (ht.symm.trans h.2) ▸ he, fun h => ⟨hr,ht.trans (hu g h).symm⟩⟩
  exact iff_of_false (fun h => hr h.1) (fun h => hr (jump_ring hc h))

end TetrominoDeposition.Sh.Mirror
