/- Le Chen. Joint readers on raw records, including all maximizers at a tie. -/
module

public import TetrominoDeposition.Sh.Slab.Read

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Slab
open Graphical Cell Endgame

variable {n : Counts} {b : Bits} {s t u : Time} {x y z q : ℤ} {cs : List ℤ}
  {ρ v r : ℝ} {X : Profile ℝ} {k : Cut}

def exitTest (ρ : ℝ) (k : Cut) (s : Time) (y : ℤ) (r : ℝ) (w : WindowRecord) : Prop :=
  ∃ p : Trail, scan w.1.1 w.1.2 s y (Ioc 0 s) p.1 p.2.1 p.2.2 ∧
    total ρ w.2 p = run ρ w.1.1 w.1.2 0 w.2 s y ∧ ¬Within k y r p

lemma run_meas (ρ : ℝ) (s : Time) (y : ℤ) :
    Measurable fun w : WindowRecord => run ρ w.1.1 w.1.2 0 w.2 s y := by
  obtain ⟨f,hm,he⟩ := causal ρ 0 s y
  simp only [run,he]
  exact hm.comp (((measurable_stopped s).comp
    (measurable_fst.fst.prodMk (marks_meas.comp measurable_fst.snd))).prodMk measurable_snd)

lemma exit_meas (ρ : ℝ) (k : Cut) (s : Time) (y : ℤ) (r : ℝ) :
    MeasurableSet {w | exitTest ρ k s y r w} := by
  apply test_exists
  intro p
  have hv : Measurable fun w : WindowRecord => total ρ w.2 p :=
    measurable_snd.eval.add measurable_const
  exact (scan_trail measurable_fst.fst measurable_fst.snd s y p).inter
    ((measurableSet_eq_fun hv (run_meas ρ s y)).inter (test_const _))

theorem readers : SlabReaders := by
  intro ρ hρ s y
  refine ⟨⟨_,run_meas ρ s y,fun _ _ _ _ => rfl⟩,?_⟩
  intro k r hr
  refine ⟨⟨_,read_measurable measurable_fst.fst measurable_fst.snd measurable_snd ρ k s y r,
    fun _ _ _ hn => (candidate_max hn hρ hr).csSup_eq⟩,
    ⟨_,exit_meas ρ k s y r,?_⟩⟩
  intro n b X hn
  rw [exit_iff]
  exact exists_congr fun p => and_congr_left' (scan_iff hn.1 (fun _ h => h.2))

/-- The flag distinguishes an unreachable input from a reachable input
whose largest reward is zero. -/
def reaches (s : Time) (y i : ℤ) (w : Counts × Bits) (p : Trail) : Prop :=
  p.2.1 = i ∧ scan w.1 w.2 s y (Ioc 0 s) p.1 p.2.1 p.2.2

def row (ρ v : ℝ) (s : Time) (y : ℤ) (w : Counts × Bits) (i : ℤ) : Bool × ℝ :=
  if ∃ p, reaches s y i w p then
    (true,(⨆ p, if reaches s y i w p then reward ρ p.1 else 0) - s * v)
  else (false,0)

lemma row_measurable (ρ v : ℝ) (s : Time) (y : ℤ) : Measurable (row ρ v s y) := by
  apply Measurable.of_eval
  intro i
  have ht (p : Trail) : MeasurableSet {w | reaches s y i w p} :=
    (test_const _).inter (scan_trail measurable_fst measurable_snd s y p)
  have hs : Measurable fun w => ⨆ p, if reaches s y i w p then reward ρ p.1 else 0 :=
    Measurable.iSup fun p => Measurable.ite (ht p) measurable_const measurable_const
  exact Measurable.ite (test_exists ht)
    (measurable_const.prodMk (hs.sub measurable_const)) measurable_const

lemma reaches_iff (hn : good n) {a : ℝ} :
    a ∈ valuesAt ρ n b 0 s x y ↔
      ∃ p, reaches s y x (n,b) p ∧ a = reward ρ p.1 := by
  constructor
  · rintro ⟨l,⟨q,hq⟩,rfl⟩
    exact ⟨(l,x,q),⟨rfl,(scan_iff (w := Ioc 0 s) hn.1 (fun _ h => h.2)).mpr hq⟩,rfl⟩
  · rintro ⟨⟨l,i,q⟩,⟨he,hp⟩,rfl⟩
    change i = x at he
    subst i
    exact ⟨l,⟨q,(scan_iff (w := Ioc 0 s) hn.1 (fun _ h => h.2)).mp hp⟩,rfl⟩

theorem rowReader : RowReader := by
  intro ρ hρ v s y
  refine ⟨_,row_measurable ρ v s y,?_⟩
  intro n b hn i
  constructor
  · intro h
    have hne : ¬∃ p, reaches s y i (n,b) p := by
      rintro ⟨p,hp⟩
      have hw : reward ρ p.1 ∈ valuesAt ρ n b 0 s i y := (reaches_iff hn).mpr ⟨p,hp,rfl⟩
      rw [best_bot.mp h] at hw
      exact hw
    rw [row,ite_eq_right hne]
  · intro q hq
    have hm := (best_coe hn bot_le).mp hq
    obtain ⟨p,hp,he⟩ := (reaches_iff hn).mp hm.1
    have hmax : IsGreatest (range fun j =>
        if reaches s y i (n,b) j then reward ρ j.1 else 0) q := by
      constructor
      · exact ⟨p,(ite_eq_left hp).trans he.symm⟩
      · rintro _ ⟨j,rfl⟩
        dsimp only
        split
        · next hj => exact hm.2 ((reaches_iff hn).mpr ⟨j,hj,rfl⟩)
        · exact (nonneg hρ p.1).trans_eq he.symm
    have hs : (⨆ j, if reaches s y i (n,b) j then reward ρ j.1 else 0) = q := hmax.csSup_eq
    rw [row,ite_eq_left ⟨p,hp⟩,hs]

end TetrominoDeposition.Sh.Slab
