/-
Le Chen. Relative profiles and measurability on all real inputs. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.InvariantTarget
public import TetrominoDeposition.Ring.RenewalClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {w : List (Letter L)}

lemma relative_meas : Measurable (relative (L := L)) :=
  Measurable.of_eval fun x => (measurable_pi_apply x).sub (measurable_pi_apply 0)

lemma launch_meas (a : Letter L) : Measurable (fun h => launch h a) := by
  apply Measurable.of_eval
  intro x
  let p := fun j : ℤ => j ∈ footprint a.2 ∧ a.1 + j = x
  by_cases he : ∃ i, uniqueAt p i
  · obtain ⟨j,hj⟩ := he
    have eq (h : Surface L) : launch h a x =
        Cell.realStep a.2 j (fun c => h (a.1+c)) := pick_eq _ _ hj
    simp_rw [eq]
    exact (Cell.real_row_meas hj.1.1).comp (Measurable.of_eval fun c => measurable_pi_apply _)
  · have eq (h : Surface L) : launch h a x = h x := by
      unfold launch pick
      exact dite_eq_right he
    simp_rw [eq]
    exact measurable_pi_apply x

lemma run_meas (w : List (Letter L)) : Measurable (run w) := by
  induction w using List.reverseRecOn with
  | nil => exact measurable_id
  | append_singleton w a ih =>
    rw [show run (w ++ [a]) = (fun h => launch h a) ∘ run w from funext (run_snoc w a)]
    exact (launch_meas a).comp ih

lemma evolve_meas [NeZero L] (n : ℕ) : Measurable (evolve (L := L) n) := by
  let f := fun p : Surface L × (Fin n → Letter L) => run (List.ofFn p.2) p.1
  have mf : Measurable f := measurable_from_prod_countable_left fun u => run_meas (List.ofFn u)
  have mz : Measurable (fun z : Stream L => fun i : Fin n => z i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  unfold evolve
  simp only [prefix_list]
  exact relative_meas.comp (mf.comp (measurable_fst.prodMk (mz.comp measurable_snd)))

lemma relative_sub (h : Surface L) (d : ℝ) :
    relative (fun x => h x + d) = relative h := by
  funext x
  exact add_sub_add_right_eq_sub _ _ _

lemma relative_run (hw : Fits w) (h : Surface L) :
    relative (run w (relative h)) = relative (run w h) := by
  change relative (run w (fun x => h x - h 0)) = _
  simp_rw [sub_eq_add_neg]
  rw [run_shift hw,relative_sub]

lemma same_relative (hw : Fits w) {h k : Surface L} (he : relative h = relative k) :
    relative (run w h) = relative (run w k) := by
  rw [← relative_run hw h,he,relative_run hw]

lemma Fits.rev (hw : Fits w) : Fits w.reverse :=
  fun a ha => hw a (List.mem_reverse.mp ha)

lemma prefix_cut {E : Type} (z : ℕ → E) {m n : ℕ} (hm : m ≤ n) :
    (List.range n).map z = (List.range m).map z ++ (List.range (n-m)).map (later m z) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, blocks_list, prefix_list, prefix_list]
  rfl

end TetrominoDeposition.Ring
