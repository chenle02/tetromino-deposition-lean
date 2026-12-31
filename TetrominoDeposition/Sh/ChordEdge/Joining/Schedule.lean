/-
Le Chen. P:sh-chord B2. The exact dyadic remainder and the two tests at a level. Adapted from
Cell/Edge/Joining and Cell/Edge/JoinLevels. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Balance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
open Edge (lev lev_coe nnJ nnJ_ge nn_lev)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

/-- Remaining normalized time before test i, including at the stopping level. -/
def left (t : Time) (i : ℕ) : ℝ :=
  t * ((i:ℝ)^2 + 4*i + 6) / (6*2^i)

lemma left_nonneg (t : Time) (i : ℕ) : 0 ≤ left t i := by unfold left; positivity

lemma left_zero (t : Time) : left t 0 = (t:ℝ) := by unfold left; norm_num

lemma left_step (t : Time) (hJ : 0 < J) (i : ℕ) :
    left t i = left t (i+1) + nnJ J i * (lev t J i:ℝ) := by
  rw [nn_lev t hJ i]
  unfold left
  push_cast
  rw [pow_succ]
  field_simp
  ring

def centre (t : Time) (d : ℝ) (i : ℕ) := (1-d/2)*left t i

def threshold (t : Time) (d : ℝ) (J i : ℕ) := d/16 * nnJ J i * (lev t J i:ℝ)

lemma start_test (t : Time) (d : ℝ) (hJ : 0 < J) : threshold t d J 0 = d/16*t/12 := by
  rw [threshold,mul_assoc,nn_lev t hJ 0]
  norm_num
  ring

lemma last_test (t : Time) (hd : 0 < d) (hJ : 0 < J) (i : ℕ) :
    threshold t d J i ≤ d/16 * left t i := by
  rw [threshold,mul_assoc,left_step t hJ i]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (left_nonneg _ _)) (by positivity)

lemma next_test (t : Time) (hd : 0 < d) (J i : ℕ) :
    d/32 * nnJ J i * (lev t J i:ℝ) ≤ threshold t d J (i+1) := by
  have hl : (lev t J (i+1):ℝ) = lev t J i / 2 := by
    rw [lev_coe,lev_coe,pow_succ]
    ring
  have hn : (nnJ J i:ℝ) ≤ nnJ J (i+1) := by
    exact_mod_cast (show nnJ J i ≤ nnJ J (i+1) by unfold nnJ; gcongr; omega)
  rw [threshold,hl]
  calc
    _ = d/16 * nnJ J i * ((lev t J i:ℝ)/2) := by ring
    _ ≤ _ := by gcongr

/-- The desired displacement for the current block subtracts the centre
of the remaining time after this level. -/
def plan (ρ : Measure Film) (F : Time → Kit) (t : Time) (J : ℕ) (x : ℤ) (v₀ d : ℝ) : Plan :=
  ⟨fun i => F (lev t J i),nnJ J,
    fun i y => count ((F (lev t J i)).avg ρ) (nnJ J i) (y - centre t d (i+1)),x,v₀⟩

variable {F : Time → Kit} {x : ℤ}

omit [IsProbabilityMeasure ρ] in
lemma timing (hμ : 0 < chordClock μ) (hf : ∀ l : Time, Rules μ l (F l))
    (hJ : 0 < J) (i : ℕ) :
    chordTime μ (left t i) + (plan ρ F t J x v d).tot i = chordTime μ t := by
  induction i with
  | zero => simp [left_zero,Plan.tot]
  | succ i ih =>
    rw [Plan.tot_succ,← add_assoc,← ih]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_add,Boxes.duration hμ (left_nonneg _ _),Boxes.duration hμ (left_nonneg _ _)]
    change _ + (((nnJ J i) • (F (lev t J i)).l:Time):ℝ) = _
    rw [(hf _).time,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,
      Boxes.duration hμ (NNReal.coe_nonneg _),left_step t hJ i]
    ring

lemma level (hc : Inputs μ ρ frames labels) (hf : ∀ l : Time, Rules μ l (F l))
    (hJ : 0 < J) (hC : 0 < C) (hd : 0 < d) (hl : (0:ℝ) < lev t J i)
    (hs : ∀ b, Stats ρ (F (lev t J i)) b v M (lev t J i) C (turn d (lev t J i) b))
    (x y : ℤ) (hy : |(y:ℝ) - centre t d i| ≤ threshold t d J i) :
    let pl := plan ρ F t J x v d
    ρ {g | threshold t d J (i+1) < |(y:ℝ) - centre t d (i+1) -
      ((pl.kit i).blk pl.v0 (pl.typ i y) (pl.nn i) 0 0 g).1|} ≤
      ENNReal.ofReal ((8+2*C) / ((d/32)^2*nnJ J i)) := by
  have hn : 1 ≤ nnJ J i := by
    exact_mod_cast (le_trans (by exact_mod_cast hJ : (1:ℝ) ≤ J) (nnJ_ge J i))
  refine step hc (hf _) hC hl hd hs _ hn (next_test _ hd _ _)
    (z:=(y:ℝ) - centre t d (i+1)) ?_
  unfold centre at hy ⊢
  rw [left_step t hJ i] at hy
  unfold threshold at hy
  convert hy using 2
  ring

end TetrominoDeposition.Sh.ChordEdge.Joining
