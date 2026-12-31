/-
T:sh-order, P:sh-chord, K3. Recover each firing from its marked count. Adapts Cell/ColourJumps.lean.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Sh.Mirror.Tally
public import TetrominoDeposition.Cell.FilmTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

open scoped Topology

abbrev Split := ℤ → Mark → Time → ℕ

def total (c : Split) : Counts := fun a t => ∑ g, c a g t

def turn (c : Split) : Split := fun a g => c (anchor a g) (mark g)

def paths (c : Split) : Prop :=
  ∀ a g, c a g 0 = 0 ∧ Monotone (c a g) ∧ IsCadlag (c a g)

def jumps (f : Time → ℕ) (t : Time) : Prop :=
  0 < t ∧ ∀ s, s < t → f s < f t

lemma total_meas : Measurable total :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    Finset.measurable_fun_sum _ fun _ _ => measurable_id.eval.eval.eval

lemma total_count (n : Counts) (b : Marks) : total (count n b) = n :=
  funext fun a => funext fun t => count_total n b a t

variable {n : Counts} {b : Marks} {a : ℤ} {g : Mark} {t : Time} {c : Split}

lemma mono_tally (b : ℕ → Mark) (g : Mark) : Monotone (fun k => tallyAt b k g) :=
  monotone_nat_of_le_succ fun k => by
    rw [tally_succ, Pi.add_apply]
    exact Nat.le_add_right _ _

lemma count_paths (hn : regular n) (b : Marks) : paths (count n b) := by
  intro i e
  have h : count n b i e = (fun k => tallyAt (fun l => b (i,l)) k e) ∘ n i :=
    funext fun _ => count_eq _ _ _ _ _
  rw [h]
  exact ⟨by simp [(hn i).1, tallyAt], (mono_tally _ _).comp (hn i).2.1,
    (hn i).2.2.1.continuous_comp continuous_of_discreteTopology⟩

lemma paths.turn (hc : paths c) : paths (turn c) := fun _ _ => hc _ _

lemma paths.total (hc : paths c) (i : ℤ) :
    total c i 0 = 0 ∧ Monotone (total c i) ∧ IsCadlag (total c i) := by
  refine ⟨Finset.sum_eq_zero fun g _ => (hc i g).1,
    fun _ _ h => Finset.sum_le_sum fun g _ => (hc i g).2.1 h, ?_⟩
  suffices h : ∀ s : Finset Mark, IsCadlag (fun u => ∑ g ∈ s, c i g u) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    simp only [Finset.sum_insert he]
    exact (hc i e).2.2.continuous_comp₂ ih (φ := Nat.add) (by fun_prop)

lemma ring_iff (hm : Monotone (n a)) : ring n a t ↔ jumps (n a) t := by
  constructor
  · exact fun hr => ⟨hr.1, fun _ hs => (hm.le_leftLim hs).trans_lt hr.2⟩
  rintro ⟨ht, h⟩
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he := hm.tendsto_leftLim t
  rw [nhds_discrete, tendsto_pure] at he
  obtain ⟨s, hs, hs'⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨ht, hs ▸ h s hs'⟩

lemma count_jump (hn : regular n) :
    jumps (count n b a g) t ↔ fires n b a t g := by
  have hm := (hn a).2.1
  have eq : count n b a g = (fun k => tallyAt (fun l => b (a,l)) k g) ∘ n a :=
    funext fun _ => count_eq _ _ _ _ _
  constructor
  · rintro ⟨ht,h⟩
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    have he := hm.tendsto_leftLim t
    rw [nhds_discrete, tendsto_pure] at he
    obtain ⟨s, hs, hs'⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    have hi := h s hs'
    rw [eq, comp_apply, comp_apply, hs] at hi
    have hr : ring n a t := ⟨ht, lt_of_not_ge fun hle => hi.not_ge (mono_tally _ _ hle)⟩
    refine ⟨hr, ?_⟩
    rw [((hn a).2.2.2.2 t hr).1, tally_succ, Pi.add_apply, unitVec] at hi
    split at hi
    · assumption
    omega
  · rintro ⟨hr, hg⟩
    refine ⟨hr.1, fun s hs => ?_⟩
    rw [eq, comp_apply, comp_apply, ((hn a).2.2.2.2 t hr).1, tally_succ, Pi.add_apply,
      unitVec, ite_eq_left hg]
    exact Nat.lt_succ_of_le (mono_tally _ _ (hm.le_leftLim hs))

/-- Transport the clock clauses that depend on the law. Path regularity
is supplied separately since the time index is uncountable. -/
lemma transport_clocks {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
    {N : Ω → Counts} {M : S → Counts} (h : Clocks P N) (m : Measurable M)
    (he : IdentDistrib N M P Q)
    (hp : ∀ᵐ ω ∂Q, ∀ i, M ω i 0 = 0 ∧ Monotone (M ω i) ∧ IsCadlag (M ω i)) :
    Clocks Q M := by
  obtain ⟨mn,_,hi,hj,hl⟩ := h
  refine ⟨m,hp,Chord.carry_independence mn m he (fun i f => f i)
    (fun _ => measurable_pi_apply _) hi, ?_, ?_⟩
  · intro i k u hu
    exact Chord.carry_independence mn m he
      (fun j : Fin k => fun f => f i (u j.succ) - f i (u j.castSucc))
      (fun _ => by fun_prop) (hj i k u hu)
  · intro i s t hst
    have hv : Measurable (fun f : Counts => f i t - f i s) := by fun_prop
    exact (he.comp hv).hasLaw (hl i s t hst)

end TetrominoDeposition.Sh.Mirror
