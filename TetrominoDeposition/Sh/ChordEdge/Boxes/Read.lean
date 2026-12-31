/-
Le Chen. P:sh-chord B1. Reading an exact passage and a finite list of outputs on a clipped
record. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Rows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

/-- A successful probe and a failed next probe detect the exact integer value. -/
def hit (t : Time) (x y q : ℤ) (f : Film) :=
  probe (initialWindow t) x y q (tape f) ∧ ¬ probe (initialWindow t) x y (q+1) (tape f)

lemma exact_meas (t : Time) (x y q : ℤ) : MeasurableSet {f | hit t x y q f} :=
  (tape_meas (probe_meas _ _ _ _)).inter (tape_meas (probe_meas _ _ _ _)).compl

lemma exact_iff (hf : readyFilm f) (s : Time) :
    hit t x y q (excerpt s t f) ↔ passage (frames f) (labels f) s (s+t) x y = ↑q := by
  rw [hit,probe_excerpt hf,probe_excerpt hf]
  change (↑q ≤ passage (frames f) (labels f) s (s+t) x y ∧
    ¬ ↑(q+1) ≤ passage (frames f) (labels f) s (s+t) x y) ↔ _
  cases passage (frames f) (labels f) s (s+t) x y with
  | bot => simp
  | coe a => simp only [WithBot.coe_le_coe,WithBot.coe_eq_coe]; omega

lemma exact_roll (hf : readyFilm f) (t : Time) (i x y q : ℤ) :
    hit t (x+i) (y+i) q (early t (roll i f)) ↔ hit t x y q (early t f) := by
  rw [← roll_early]
  have hz : excerpt 0 t f = early t f := by rw [excerpt,late_zero]
  rw [← hz, hit, hit, shift_probe hf, shift_probe hf]

open Classical

variable {m : ℕ} {a : ℝ} {F : ℤ → ℤ → ℝ}

/-- Output offset from z, input offset from the output, and ordinary reward. -/
def entry (t : Time) (m : ℕ) (a : ℝ) (F : ℤ → ℤ → ℝ) (z : ℤ)
    (u : ℤ × ℤ × ℤ) (f : Film) : ℝ :=
  if u.1 ∈ Icc 0 (m : ℤ) then
    if hit t (z + u.1 + u.2.1) (z + u.1) u.2.2 f then F u.2.1 u.2.2 else a
  else a

def read (t : Time) (m : ℕ) (a : ℝ) (F : ℤ → ℤ → ℝ) (z : ℤ) (f : Film) : ℝ :=
  ⨆ u, entry t m a F z u f

lemma read_meas (t : Time) (m : ℕ) (a : ℝ) (F : ℤ → ℤ → ℝ) (z : ℤ) :
    Measurable (read t m a F z) := by
  refine Measurable.iSup fun u => ?_
  unfold entry
  split
  · exact Measurable.ite (exact_meas _ _ _ _) measurable_const measurable_const
  · exact measurable_const

lemma read_roll (hf : readyFilm f) (i z : ℤ) :
    read t m a F (z + i) (early t (roll i f)) = read t m a F z (early t f) := by
  apply iSup_congr
  intro u
  unfold entry
  rw [show z + i + u.1 + u.2.1 = z + u.1 + u.2.1 + i by ring,
    show z + i + u.1 = z + u.1 + i by ring]
  simp only [exact_roll hf]

/-- The actual finite options, including the fixed fallback. -/
def options (t s : Time) (m : ℕ) (a : ℝ) (F : ℤ → ℤ → ℝ) (z : ℤ) (f : Film) : Set ℝ :=
  insert a {w | ∃ y ∈ Icc z (z + (m : ℤ)), ∃ x q : ℤ,
    passage (frames f) (labels f) s (s+t) x y = ↑q ∧ w = F (x-y) q}

lemma options_fin (hf : readyFilm f) (s : Time) :
    (options t s m a F z f).Finite := by
  let W : Window := ⟨(s,s+t),le_self_add⟩
  let D (y : ℤ) := choices (frames f) (labels f) y W .output
  have hd : (⋃ y ∈ Icc z (z + (m : ℤ)), D y).Finite :=
    (finite_Icc _ _).biUnion fun _ _ => finite_choices hf.1 hf.2
  apply Set.Finite.insert
  refine (hd.image fun u => F u.1 u.2).subset ?_
  rintro _ ⟨y,hy,x,q,hq,rfl⟩
  refine ⟨(x-y,q),mem_biUnion hy ?_,rfl⟩
  change passage (frames f) (labels f) s (s+t) (y + (x-y)) y = ↑q
  rwa [show y + (x-y) = x by ring]

lemma read_options (hf : readyFilm f) (s : Time) :
    IsGreatest (options t s m a F z f) (read t m a F z (excerpt s t f)) := by
  have he : Set.range (fun u => entry t m a F z u (excerpt s t f)) = options t s m a F z f := by
    ext w
    constructor
    · rintro ⟨⟨i,j,d⟩,rfl⟩
      simp only [entry,options]
      split_ifs with hi hq
      · right
        refine ⟨z+i,⟨by linarith [hi.1], by linarith [hi.2]⟩,
          z+i+j,d,(exact_iff hf s).mp hq,?_⟩
        simp
      · exact .inl rfl
      · exact .inl rfl
    · rintro (rfl | ⟨y,hy,x,q,hq,rfl⟩)
      · exact ⟨(-1,0,0),by simp [entry]⟩
      · refine ⟨(y-z,x-y,q),?_⟩
        have ht : y-z ∈ Icc 0 (m : ℤ) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
        simp only [entry,ite_eq_left ht,show z+(y-z) = y by ring,show y+(x-y) = x by ring,
          exact_iff hf,hq,ite_true]
  unfold read iSup
  rw [he]
  exact (show (options t s m a F z f).Nonempty from ⟨a,.inl rfl⟩).isGreatest_csSup
    (options_fin hf s)

lemma read_initial (hf : readyFilm f) :
    IsGreatest (options t 0 m a F z f) (read t m a F z (early t f)) := by
  simpa only [excerpt,late_zero] using
    (read_options (t:=t) (m:=m) (a:=a) (F:=F) (z:=z) hf 0)

end TetrominoDeposition.Sh.ChordEdge.Boxes
