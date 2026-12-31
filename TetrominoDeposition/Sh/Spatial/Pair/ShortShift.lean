/-
Le Chen. A counted site belongs to a single-source near set. Book, Chapter 20.
Compare Cell/PairedContactsEndSites.
-/
module

public import TetrominoDeposition.Sh.Spatial.Gains.Lift
public import TetrominoDeposition.Sh.AnchorMeeting.Selection
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment.PairBound

open Graphical
open Cell.TwoProfiles (good_shift route_shift shift_shift_counts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma shifted_clocks (hc : Clocks P N) (d : ℤ) :
    Clocks P (fun w => shift d (N w)) :=
  ⟨Measurable.of_eval (fun i => hc.1.eval (a := i+d)),
   hc.2.1.mono (fun _ h i => h (i+d)),
   hc.2.2.1.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel),
   fun i => hc.2.2.2.1 (i+d),fun i => hc.2.2.2.2 (i+d)⟩

variable {x : Counts} {t s : Time}

private lemma free_shift (hx : good x) (t : Time) (i d : ℤ) :
    AnchorTest.free (shift d x) t (i-d) = AnchorTest.free x t i := by
  have flat {y : Counts} (hy : good y) (z : ℤ) :
      xi 1 y t 0 z = AnchorTest.free y t z := by
    simpa only [xi,AnchorTest.free,zero_mul,add_zero] using run_score hy t 0 z
  rw [← flat (good_shift hx d), ← flat hx, Meeting.height_shift hx, zero_mul, sub_zero]

private lemma best_shift (x : Counts) (s t : Time) (i d : ℤ) :
    best 1 (shift d x) full s t (i-d) 0 = best 1 x full s t i d := by
  have eq : valuesAt 1 (shift d x) full s t (i-d) 0 = valuesAt 1 x full s t i d := by
    ext v
    constructor
    · rintro ⟨cs,⟨q,hq⟩,rfl⟩
      have h := route_shift hq (-d)
      rw [shift_shift_counts, sub_neg_eq_add, zero_add, sub_neg_eq_add, sub_add_cancel] at h
      exact ⟨cs,⟨q,h⟩,rfl⟩
    · rintro ⟨cs,⟨q,hq⟩,rfl⟩
      have h := route_shift hq d
      rw [sub_self] at h
      exact ⟨cs,⟨q,h⟩,rfl⟩
  unfold best
  rw [eq]

/-- Count each price's sites against the two single-source counts at the
same allowance and age. No tie-breaking or change of time is needed. -/
lemma short_near (hx : good x) (hst : s ≤ t) (n : ℕ) (a : ℤ) (h : ℝ)
    (h₀ : (sites x t (t-s) h).Finite)
    (h₁ : (sites (shift n x) t (t-s) h).Finite) :
    near x t s n a h ≤ count x t (t-s) h + count (shift n x) t (t-s) h := by
  have hf := h₀.union (h₁.image (fun i : ℤ => i + n))
  unfold near count
  refine (ncard_le_ncard ?_ hf).trans ((ncard_union_le _ _).trans
    (add_le_add le_rfl (ncard_image_le h₁)))
  intro i hi
  have h0 : AnchorTest.free x t 0 ≤ optimum x t n a := le_max_left _ _
  have h1 : (a:ℝ) + AnchorTest.free x t n ≤ optimum x t n a := le_max_right _ _
  simp only [mem_ofPred_eq, total, joint, arrival, Contacts.priced, Contacts.arrivalScore,
    List.toFinset_cons, List.toFinset_nil, LawfulSingleton.insert_empty_eq, Finset.sup_singleton,
    WithBot.coe_zero, add_zero, max_add, le_max_iff] at hi
  rcases hi with hl | hr
  · left
    simp only [sites, mem_ofPred_eq, tsub_tsub_cancel_of_le hst]
    exact (WithBot.coe_le_coe.mpr (sub_le_sub h0 (le_refl h))).trans hl
  · refine Or.inr ⟨i-n,?_,sub_add_cancel _ _⟩
    have ht := free_shift hx t (n:ℤ) n
    rw [sub_self] at ht
    simp only [sites, mem_ofPred_eq, tsub_tsub_cancel_of_le hst, ht, best_shift, free_shift hx]
    rw [add_right_comm] at hr
    apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := (a:ℝ)))).mp
    rw [← WithBot.coe_add]
    exact (WithBot.coe_le_coe.mpr (by linarith only [h1] :
      AnchorTest.free x t n - h + (a:ℝ) ≤ optimum x t n a - h)).trans hr

end TetrominoDeposition.Sh.AnchorMoment.PairBound
