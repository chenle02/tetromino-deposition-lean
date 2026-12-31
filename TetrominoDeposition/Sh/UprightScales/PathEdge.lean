/-
Le Chen. T:sh-order, I4a, following SQ1 Q4f. The first exit of any maximizing word. Book,
Chapter 20. Adapted from Sh/Scales/PathEdge.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathForward

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T p τ : Time} {v B h C c z w D : ℝ}
variable {n : Counts} {R r : ℝ}

lemma steps {x y q : ℤ} {s : Time} {U : Set Time} {cs : List ℤ}
    (hr : Route n (marks full) s x U cs y q) : ∀ i ∈ cs, |i| ≤ (1 : ℤ) := by
  induction hr with
  | stop => simp
  | @step _ _ _ _ g c _ _ _ _ fire _ _ read _ ih =>
    have he : cell true = g := fire.2
    rw [← he,(cell_data true).2.1] at read
    simp at read
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · rw [abs_le]
      omega
    · exact ih _ h

def edge (R : ℝ) : ℤ := ⌊R⌋ + 1

lemma first_edge (hR : 0 ≤ R) {cs : List ℤ} (hs : ∀ i ∈ cs, |i| ≤ (1 : ℤ))
    (he : ∃ k : ℕ, k ≤ cs.length ∧ R < |((cs.take k).sum : ℝ)|) :
    ∃ k : ℕ, R < |((cs.take k).sum : ℝ)| ∧
      ((cs.take k).sum = edge R ∨ (cs.take k).sum = -edge R) := by
  classical
  obtain ⟨hk,hfar⟩ := Nat.find_spec he
  cases hf : Nat.find he with
  | zero => rw [hf] at hfar; simp [hR.not_gt] at hfar
  | succ k =>
    rw [hf] at hfar hk
    have hm := Nat.find_min he (show k < Nat.find he by omega)
    have hsmall : |((cs.take k).sum : ℝ)| ≤ R :=
      le_of_not_gt fun hlt => hm ⟨by omega,hlt⟩
    have lo : |(cs.take k).sum| ≤ ⌊R⌋ := Int.le_floor.mpr (by simpa using hsmall)
    have up : ⌊R⌋ < |(cs.take (k+1)).sum| := Int.floor_lt.mpr (by simpa using hfar)
    have hstep := hs cs[k] (List.getElem_mem hk)
    refine ⟨k+1,hfar,?_⟩
    rw [List.take_succ_eq_append_getElem hk,List.sum_append,List.sum_singleton] at up ⊢
    have hu := (abs_add_le (cs.take k).sum cs[k]).trans (add_le_add lo hstep)
    have eq := (le_antisymm hu (by omega))
    rcases le_total 0 ((cs.take k).sum + cs[k]) with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans eq)
    · rw [abs_of_nonpos h] at eq
      exact Or.inr (by unfold edge; omega)

/-- At a first exit there are only two possible sites. Cut there, using
one upper bound for every suffix ending at zero. -/
lemma trapped (hn : good n) (hv : 0 ≤ v) (hh : 0 < h) (hR : 0 ≤ R)
    (hscale : 2 * (r + v + 2 * z * B) ≤ h * R)
    (hr : anchorField (3/4) n ∉ gridEvent (grid T) (edge R) v r)
    (hl : anchorField (3/4) n ∉ gridEvent (grid T) (-edge R) v r)
    (hs : ¬ Upright.Scale.Excess n T {0} v B h z)
    (hbot : T * v - z * B ≤ flat T 0 (anchorField (3/4) n)) : ¬ Upright.Scale.Escape n T R := by
  rintro ⟨cs,x,hw,hex⟩
  obtain ⟨k,hfar,hk⟩ := first_edge hR (steps hw.1.choose_spec) hex
  rw [flat_run hn] at hbot
  rw [flat_score_eq_run hn] at hw
  obtain ⟨p,d,hp,hd,hsum⟩ := flat_prefix_cut hn hw k
  let i := (cs.take k).sum
  have hf : run (3/4) n full 0 0 p i ≤ (p : ℝ) * v + (r + v) :=
    forward v hv hn (by unfold i; rcases hk with h|h <;> rw [h]; exact hr; exact hl) hp
  have hlate : d - ((T : ℝ) - p) * v + h / 2 * |(i : ℝ)| ≤ z * B := by
    apply le_of_not_gt
    intro hbad
    apply hs
    refine ⟨T - p, tsub_le_self, 0, rfl, i, d, ?_, ?_⟩
    · rwa [tsub_tsub_cancel_of_le hp]
    · simpa only [NNReal.coe_sub hp, Int.cast_zero, sub_zero] using hbad
  change R < |(i : ℝ)| at hfar
  change _ ≤ run (3/4) n full 0 0 p i + d at hsum
  linarith only [hbot,hsum,hf,hlate,hscale,mul_lt_mul_of_pos_left hfar hh]

lemma escape_bound (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Tails.{u} v T B h C c) (hv : 0 ≤ v) (hB : 0 < B) (hh : 0 < h)
    {m : ℝ} (hm : 1 ≤ m) (hm' : C * Real.exp (-(c * m)) ≤ 1 / 8)
    (hw : 4 * m * (B / h) ≤ w) (hc : Connect.{u} v τ D w C)
    {B' h' : ℝ} (ht' : Tails.{u} v (T+τ) B' h' C c) (hB' : 0 < B') (hh' : 0 < h')
    (hz : 1 ≤ z) (hR : 0 ≤ R)
    (hscale : 2 * (z * B' + C * D + m * B + v + 2 * z * B) ≤ h * R) :
    P.real {ω | Upright.Scale.Escape (N ω) T R} ≤ 6 * C * Real.exp (-(c * z)) := by
  let E := C * Real.exp (-(c * z))
  let A (i : ℤ) := field N ⁻¹' gridEvent (grid T) i v (z * B' + C * D + m * B)
  let S := {ω | Upright.Scale.Excess (N ω) T {0} v B h z}
  let L := {ω | z * B < (T : ℝ) * v - Upright.field N T 0 0 ω}
  have hf (i : ℤ) : P.real (A i) ≤ 2 * E :=
    (grid_bound I H ht hB hh hm hm' hw hc _ (grid_le T) i (z * B')).trans
      (mul_le_mul_of_nonneg_left (upper I H ht' hB' hh' hz) (by norm_num))
  have hs : P.real S ≤ E := by
    apply (ht Ω P N H z hz).1
    rintro i rfl j rfl
    simpa using (div_pos hB hh).le
  have hl : P.real L ≤ E := (ht Ω P N H z hz).2 T le_rfl
  have hu : P.real (A (edge R) ∪ A (-edge R) ∪ (S ∪ L)) ≤
      (2 * E + 2 * E) + (E + E) :=
    (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (hf _) (hf _)))
      ((measureReal_union_le _ _).trans (add_le_add hs hl)))
  refine le_trans (mono_ae ?_) (hu.trans (by unfold E; linarith))
  filter_upwards [(fields I H).1] with ω hn hex
  by_contra hbad
  refine trapped hn hv hh hR hscale (fun h' => hbad (.inl (.inl h')))
    (fun h' => hbad (.inl (.inr h'))) (fun h' => hbad (.inr (.inl h'))) ?_ hex
  exact sub_le_comm.mp (le_of_not_gt fun h' => hbad (.inr (.inr h')))

end TetrominoDeposition.Sh.UprightScales.Path
