/- Le Chen. Count all matches in the open gaps of the selected trace. Book, Chapter 13. -/
module

public import TetrominoDeposition.EveryJar.RepeatTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function

namespace TetrominoDeposition.EveryJar.Repeat

open Graphical Cell Cell.Retention

variable {O A D : JarHistory} {t u s T : Time} {y a x : ℤ} {g : Mark} {f e : Bool}
  {p : Key} {l : List (Key × ℤ)} {w : Set Time}

abbrev Data := (JarHistory × JarHistory) × Bits

lemma matches_meas (t : Time) (p : Key) (l : List (Key × ℤ)) :
    Measurable fun d : Data => (jarMatchesAt d.1.1 d.1.2 d.2 t p l).card := by
  let ok (j : ℕ) (d : Data) :=
    stamp d.1.2.1 t (p.1,j) ∈ Ioo (jarGapStart d.1.1 t l) (stamp d.1.1.1 t p) ∧
      d.1.2.2 (p.1,j) = d.1.1.2 p ∧ d.2 (p.1,j) = true
  have ml : Measurable fun d : Data => jarGapStart d.1.1 t l := by
    cases l with
    | nil => exact measurable_const
    | cons z l => exact stamp_measurable measurable_fst.fst.fst t z.1
  have mo (j : ℕ) : MeasurableSet {d | ok j d} := by
    have mj := stamp_measurable (show Measurable (fun d : Data => d.1.2.1) from
      measurable_fst.snd.fst) t (p.1,j)
    simp only [ok, mem_Ioo, Set.ofPred_and]
    exact ((measurableSet_lt ml mj).inter (measurableSet_lt mj
      (stamp_measurable measurable_fst.fst.fst t p))).inter
      ((measurableSet_eq_fun (show Measurable (fun d : Data => d.1.2.2 (p.1,j)) from
        measurable_fst.snd.snd.eval) (show Measurable (fun d : Data => d.1.1.2 p) from
        measurable_fst.fst.snd.eval)).inter (measurableSet_eq_fun measurable_snd.eval measurable_const))
  classical
  have mf : Measurable fun d : ℕ × Data =>
      ∑ j ∈ Finset.range d.1, if ok j d.2 then 1 else (0 : ℕ) :=
    measurable_from_prod_countable_right fun n => Finset.measurable_fun_sum (Finset.range n)
      fun j _ => Measurable.ite (mo j) measurable_const measurable_const
  have mn : Measurable (fun d : Data => d.1.2.1 p.1 t) := measurable_fst.snd.fst.eval.eval
  convert mf.comp (mn.prodMk measurable_id) using 1
  funext d
  simp only [comp_apply, id_eq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  unfold jarMatchesAt
  congr 1

lemma count_meas (t : Time) (l : List (Key × ℤ)) :
    Measurable fun d : Data => jarRepeats d.1.1 d.1.2 d.2 t l := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih => exact (matches_meas t z.1 l).add ih

lemma selected_trace (paths : JarParentPaths) (ho : good O.1) (f : Bool) (t : Time) (y : ℤ) :
    jarTrace O.1 O.2 t y (jarWindow f t) (jarSelected O.1 O.2 f t y).1
      (jarAncestor O.1 O.2 f t y) :=
  (((paths _ ho O.2).2 t |>.1 f).2.2 y |>.1 _ _).mpr rfl

lemma gaps_below (ht : jarTrace O.1 O.2 T y w l x) :
    (jarGaps O T l).Pairwise Disjoint ∧
      ∀ S ∈ jarGaps O T l, ∀ r ∈ S, r < jarGapStart O T l := by
  induction l generalizing y w with
  | nil => simp [jarGaps]
  | cons z l ih =>
    obtain ⟨p,c⟩ := z
    rw [jarTrace] at ht
    obtain ⟨hp,hb⟩ := ih ht.2.2.2
    have hle : jarGapStart O T l ≤ stamp O.1 T p := by
      have h := ht.2.2.2
      cases l with
      | nil => exact bot_le
      | cons q l => rw [jarTrace] at h; exact h.1.1.2.1.2.le
    rw [jarGaps, List.pairwise_cons]
    refine ⟨⟨fun S hs => disjoint_left.mpr fun _ hr h => hr.1.not_ge (hb S hs _ h).le,hp⟩,?_⟩
    intro S hs r hr
    rcases List.mem_cons.mp hs with rfl|hs
    · exact hr.2
    · exact (hb S hs r hr).trans_le hle

theorem repeat_readers (paths : JarParentPaths) : JarRepeatReaders :=
  fun t => ⟨count_meas t, fun _ ho y => (gaps_below (selected_trace paths ho true t y)).1⟩

end TetrominoDeposition.EveryJar.Repeat
