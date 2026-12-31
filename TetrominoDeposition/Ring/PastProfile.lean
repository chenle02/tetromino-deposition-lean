/-
Le Chen. Reading a sufficiently long past after a successful reverse block. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.StationaryStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {g : Mark} {z : Stream L} {k : ℕ}

/-- The index zero is the most recent launch. -/
def fromPast (n : ℕ) (z : Stream L) : Surface L :=
  relative (run ((List.range n).map z).reverse 0)

lemma fromPast_succ (n : ℕ) (z : Stream L) (hw : Landing.width (z 0).2 < L) :
    fromPast (n+1) z = relativeStep (fromPast n (later 1 z), z 0) := by
  have hw' : Fits [z 0] := by simpa only [Fits,List.mem_singleton,forall_eq] using hw
  unfold fromPast
  rw [prefix_cut z (Nat.succ_pos n),Nat.succ_sub_succ_eq_sub,Nat.sub_zero,List.reverse_append,run_append]
  change relative (run [z 0] (run _ 0)) = relative (run [z 0] (relative (run _ 0)))
  rw [relative_run hw']

lemma fromPast_eq [NeZero L] (hg : Cell.interacting g) (hw : Landing.width g < L)
    (hf : ∀ n, Fits ((List.range n).map z))
    (hk : testedBlock z k = (resetWord L g).reverse)
    {n : ℕ} (hn : (k+1)*(2*L) ≤ n) :
    fromPast n z = fromPast ((k+1)*(2*L)) z := by
  unfold fromPast
  rw [prefix_cut z hn,block_end z k,hk,List.reverse_append,List.reverse_append,
    List.reverse_reverse,run_append,run_append,run_append]
  apply same_relative (hf _).rev
  funext x
  change run _ _ x - run _ _ 0 = run _ 0 x - run _ 0 0
  have eq (p : Surface L) :
      relative (run (resetWord L g) p) = relative (run (resetWord L g) 0) := by
    funext y
    simp only [relative]
    linarith only [reset_equal hg hw p 0 y,reset_equal hg hw p 0 0]
  exact congrFun (eq _) x

variable [NeZero L]

lemma fromPast_meas (n : ℕ) : Measurable (fromPast (L := L) n) := by
  have mf : Measurable (fun z : Stream L => fun i : Fin n => z i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  let F := fun v : Fin n → Letter L => relative (run (List.ofFn v).reverse 0)
  unfold fromPast
  simpa only [F,comp_def,prefix_list] using (measurable_of_countable F).comp mf

def pastState (b : Fin (2*L) → Letter L) (z : Stream L) :=
  fromPast ((failures b (trials z)+1)*(2*L)) z

lemma pastState_meas (b : Fin (2*L) → Letter L) : Measurable (pastState b) := by
  let F := fun p : ℕ × Stream L => fromPast ((p.1+1)*(2*L)) p.2
  have mf : Measurable F := measurable_from_prod_countable_right fun k =>
    fromPast_meas ((k+1)*(2*L))
  have mt : Measurable (trials (L := L)) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  exact mf.comp (((failures_meas b).comp mt).prodMk measurable_id)

variable {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma fromPast_eventually (ha : Admissible L μ) (hg : Cell.interacting g)
    (hw : Landing.width g < L) {b : Fin (2*L) → Letter L}
    (hb : List.ofFn b = (resetWord L g).reverse) (hc : 0 < (wordLaw L μ (2*L)).real {b}) :
    ∀ᵐ z ∂streamLaw L μ, ∀ᶠ n in atTop, fromPast n z = pastState b z := by
  have h := stream_iid L μ
  filter_upwards [h.fits_ae ha,h.trials.hit_ae hc] with z hf hh
  let k := failures b (trials z)
  have he : testedBlock z k = (resetWord L g).reverse :=
    (congrArg List.ofFn (first_spec hh).1).trans hb
  exact (eventually_ge_atTop ((k+1)*(2*L))).mono fun _ hn => fromPast_eq hg hw hf he hn

end TetrominoDeposition.Ring
