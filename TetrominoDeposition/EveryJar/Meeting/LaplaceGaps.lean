/-
Le Chen. L:jar-meeting, Chapter 13. Gap tickets use only the arrival keys. A deterministic upper
endpoint is quiet almost surely, so open gaps give the same tickets as (a,b].
-/
module

public import TetrominoDeposition.EveryJar.Meeting.LaplaceMarks

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

variable {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {t : Time} {O : JarHistory}
  {l : List (Key × ℤ)} {n : Counts}

def clockRecord (O : JarHistory) : ParentHistory := ((O.1, fun _ => false), fun _ => false)

abbrev ordered (O : JarHistory) (t : Time) (l : List (Key × ℤ)) :=
  gapOrder (clockRecord O) 0 t (l.map Prod.fst)

lemma gap_start (O : JarHistory) (t : Time) (l : List (Key × ℤ)) :
    jarGapStart O t l = lastVisit (clockRecord O) 0 t (l.map Prod.fst) := by
  cases l <;> rfl

lemma head_time (O : JarHistory) (t : Time) (l : List (Key × ℤ)) :
    jarHeadTime O.1 t l = lastVisit (clockRecord O) 0 t (l.map Prod.fst) := by
  cases l <;> rfl

lemma path_order {y : ℤ} {w : Set Time} (hw : w ⊆ Ioc 0 t)
    (hp : jarPath O.1 O.2 t y w l) : ordered O t l := by
  induction l generalizing y w with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨hz, _, ht⟩ := hp
    obtain ⟨h₀, h₁⟩ := hw hz.1.2.1
    have hu : Ioo 0 (stamp O.1 t z.1) ⊆ Ioc 0 t :=
      fun _ h => ⟨h.1, h.2.le.trans h₁⟩
    refine ⟨ih hu ht, ?_⟩
    cases l with
    | nil => exact h₀
    | cons u l => exact ht.1.1.2.1.2

abbrev quiet (O : JarHistory) (t : Time) (l : List (Key × ℤ)) (n : Counts) :=
  ∀ z ∈ l, ¬ ring n z.1.1 (stamp O.1 t z.1)

lemma match_indices (O : JarHistory) (t : Time) (l : List (Key × ℤ)) (z : Key)
    (hn : regular n) (hq : ¬ ring n z.1 (stamp O.1 t z)) (b : Marks) (e : Bits) :
    jarMatchesAt O (n,b) e t z l =
      (Finset.Ico (n z.1 (jarGapStart O t l)) (n z.1 (stamp O.1 t z))).filter
        fun j => b (z.1,j) = O.2 z ∧ e (z.1,j) = true := by
  ext j
  simp only [jarMatchesAt, Finset.mem_filter, Finset.mem_range, mem_Ioo, Finset.mem_Ico]
  constructor
  · rintro ⟨hj, ⟨ha,hb⟩, hs⟩
    exact ⟨⟨le_of_not_gt fun h => ha.not_ge (arrival_le (hn z.1).2.1 h),
      lt_of_not_ge fun h => hb.not_ge (before_arrival hn hj h).le⟩, hs⟩
  · rintro ⟨⟨ha,hb⟩, hs⟩
    have hj : j < n z.1 t := hb.trans_le ((hn z.1).2.1 (arrival_horizon _ _ _ _))
    refine ⟨hj, ⟨before_arrival hn hj ha, lt_of_le_of_ne (arrival_le (hn z.1).2.1 hb) ?_⟩, hs⟩
    intro he
    apply hq
    rw [← he]
    exact (arrival_spec hn hj).1

lemma one_gap (O : JarHistory) (t : Time) (l : List (Key × ℤ)) (z : Key)
    (hn : regular n) (hq : ¬ ring n z.1 (stamp O.1 t z)) (b : Marks) (e : Bits) :
    ∏ q ∈ ticketsAt n z (lastVisit (clockRecord O) 0 t (l.map Prod.fst)) (stamp O.1 t z),
        factor (O.2 q.2) (b q.1,e q.1) =
      Real.exp (-((jarMatchesAt O (n,b) e t z l).card : ℝ)) := by
  rw [← gap_start, ticketsAt, Finset.prod_image (ticket_inj z).injOn,
    match_indices O t l z hn hq]
  let p := fun j => b (z.1,j) = O.2 z ∧ e (z.1,j) = true
  let I := Finset.Ico (n z.1 (jarGapStart O t l)) (n z.1 (stamp O.1 t z))
  change (∏ k ∈ I, if p k then Real.exp (-1) else (1:ℝ)) = Real.exp (-((I.filter p).card : ℝ))
  rw [← Finset.prod_filter p (fun _ => Real.exp (-1)), Finset.prod_const,
    ← Real.exp_natCast_mul]
  ring_nf

lemma factor_product (g : ordered O t l) (hn : regular n) (hq : quiet O t l n)
    (b : Marks) (e : Bits) :
    Real.exp (-(jarRepeats O (n,b) e t l : ℝ)) =
      ∏ q ∈ gapTickets (clockRecord O) 0 t (l.map Prod.fst) n, factor (O.2 q.2) (b q.1,e q.1) := by
  induction l with
  | nil => simp [jarRepeats, gapTickets]
  | cons z l ih =>
    have hg : ordered O t l := g.1
    rw [List.map_cons, gapTickets, Finset.prod_union (gapOrder.disjoint hg hn _ _),
      ← ih hg (fun v hv => hq v (List.mem_cons_of_mem _ hv)), jarRepeats, Nat.cast_add,
      neg_add, Real.exp_add]
    exact congrArg (· * _) (one_gap O t l z.1 hn (hq z List.mem_cons_self) b e).symm

end TetrominoDeposition.EveryJar.Meeting
