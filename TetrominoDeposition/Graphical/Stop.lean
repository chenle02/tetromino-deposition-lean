/-
Stopping retains each arrived mark and all observations through the horizon.
The map on the full product space is measurable, including on exceptional
inputs. Earlier stopping erases whatever a later stop could have revealed.
-/
module

public import TetrominoDeposition.Graphical.Marked

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Graphical

theorem measurable_stopped (t : Time) :
    Measurable (fun z : Counts × Marks => stopped z.1 z.2 t) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun u =>
    ((measurable_pi_apply (min u t)).comp ((measurable_pi_apply i).comp measurable_fst)))
    (Measurable.of_eval fun j => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.eval.eval)
    measurable_snd.eval measurable_const

theorem stop_twice {n : Counts} (hn : ∀ a, Monotone (n a)) (b : Marks)
    {s t : Time} (h : s ≤ t) :
    stopped (stopped n b t).1 (stopped n b t).2 s = stopped n b s := by
  refine Prod.ext ?_ ?_
  · funext a u
    simp [stopped, min_assoc, min_eq_left h]
  · funext j
    by_cases hj : j.2 < n j.1 s
    · simp [stopped, min_eq_left h, hj, hj.trans_le (hn j.1 h)]
    · simp [stopped, min_eq_left h, hj]

theorem stopped_same (n n' : Counts) (b b' : Marks) (t : Time)
    (hc : ∀ a u, u ≤ t → n a u = n' a u)
    (hb : ∀ a k, k < n a t → b (a,k) = b' (a,k)) :
    stopped n b t = stopped n' b' t := by
  refine Prod.ext ?_ ?_
  · exact funext fun a => funext fun u => hc a _ (min_le_right u t)
  · funext p
    obtain ⟨a, k⟩ := p
    by_cases hk : k < n a t
    · simp [stopped, ← hc a t le_rfl, hk, hb _ _ hk]
    · simp [stopped, ← hc a t le_rfl, hk]

theorem stopped_latest (n : Counts) (b : Marks) (T : Time) (x : ℤ)
    (w : Set Time) : latest (stopped n b T).1 (stopped n b T).2 T x w = latest n b T x w := by
  funext p
  simp only [latest, visible_stopped, stamp, arrival_stopped]

end TetrominoDeposition.Graphical
