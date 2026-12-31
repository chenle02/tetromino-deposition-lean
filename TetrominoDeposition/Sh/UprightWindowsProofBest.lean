/-
Le Chen. T:sh-order, I12e. Maxima shift by the two endpoint constants. Adapted from
Exchange.WindowsBest. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofRead
public import TetrominoDeposition.Sh.UprightWindowsProofPartner
public import TetrominoDeposition.Exchange.WindowsBest

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (idle_six runs_iff idle_iff)
open Bar (sMax edgeMarks)
open Graphical (Time)

universe u

variable {s s' : System} {V : Pair} {L H : ℝ} {A : Bool → ℝ} {J : Bool}

lemma idle_le (paths : UprightPaths.{u}) (hs : Admissible s) {p : History} {c : ℝ}
    (hp : s.Runs (some (none,false)) J p c) : c + pay p ≤ best s J := by
  obtain ⟨h1,h2⟩ := runs_iff.mp hp
  have ho : offer s J p.start c := by cases J <;> exact h2
  have he : s.rest-s.rest = -((0:Time):ℝ) := by simp
  have hv := seg_le paths hs le_rfl le_rfl (clock_times hs).2.2.1 he
    (i := p.start) (j := p.finish) ⟨idle_iff.mp h1,rfl,rfl⟩
  have h := hv.trans (quarter_mono ((Bar.Winner.free hs.good edgeMarks s.hor.toNNReal
    (p.start+s.cut.2)).2 (mem_range_self (p.finish+s.cut.2))))
  rw [← WithBot.coe_le_coe (α := ℝ),← mx_eq hs,WithBot.coe_add]
  exact (add_le_add le_rfl h).trans (choose_le (v := fun x =>
    quarter (sMax s.counts edgeMarks s.hor.toNNReal x)) ho)

lemma idle_attained (paths : UprightPaths.{u}) (hs : Admissible s) (J : Bool) :
    ∃ p c, s.Runs (some (none,false)) J p c ∧ best s J = c + pay p := by
  have hb : mx s J ≠ ⊥ := (mx_eq hs J).symm ▸ WithBot.coe_ne_bot
  obtain ⟨i,c,r,ho,hv,he⟩ := choose_attained hb
  obtain ⟨x,hx⟩ := (Bar.Winner.free hs.good edgeMarks s.hor.toNNReal (i+s.cut.2)).1
  change quarter (sMax _ _ _ _) = _ at hv
  rw [← hx] at hv
  have he₀ : s.rest-s.rest = -((0:Time):ℝ) := by simp
  obtain ⟨p,⟨hp,hi,_⟩,h⟩ := seg_attain (i := i) (j := x-s.cut.2) (r := r) paths hs
    le_rfl le_rfl ((neg_nonpos.mpr hs.time.1.le).trans (clock_times hs).1.le)
    (clock_times hs).2.2.1 he₀ (by rw [sub_add_cancel]; exact hv)
  refine ⟨p,c,runs_iff.mpr ⟨idle_iff.mpr hp,?_⟩,?_⟩
  · rw [hi]
    cases J <;> exact ho
  · rw [h]
    exact WithBot.coe_injective ((mx_eq hs J).symm.trans he)

lemma Match.best_le (h : Match s s' V L A H) (paths : UprightPaths.{u}) (J : Bool) :
    best s J + A J + H ≤ best s' J := by
  obtain ⟨p,c,hp,he⟩ := idle_attained paths h.good J
  obtain ⟨p',c',hp',hle,_⟩ := h.partner idle_six hp (by linarith [h.pos])
  rw [he]
  exact hle.trans (idle_le paths h.good' hp')

theorem Match.best_eq (h : Match s s' V L A H) (paths : UprightPaths.{u}) (J : Bool) :
    best s' J = best s J + A J + H :=
  le_antisymm (by linarith [h.symm.best_le paths J]) (h.best_le paths J)

theorem Match.normalized (h : Match s s' V L A H) (paths : UprightPaths.{u})
    {o : ZeroOption} (ho : o ∈ sixOptions) {p : History} {c : ℝ} (hp : s.Runs o J p c)
    (hs : best s J - 5*L ≤ c + pay p) :
    ∃ p' c', s'.Runs o J p' c' ∧ c + pay p - best s J ≤ c' + pay p' - best s' J ∧
      p'.restrict V.a V.b = p.restrict V.a V.b := by
  obtain ⟨p',c',h1,h2,h3⟩ := h.partner ho hp hs
  exact ⟨p',c',h1,by rw [h.best_eq paths]; linarith,h3⟩

end TetrominoDeposition.Sh.Upright.Windows
