module

public import TetrominoDeposition.Ring.Jump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {n : Counts} {u t : Time} {i : ZMod L}

lemma total_le_prior (hn : regular n) (htu : t < u) :
    total (sites L n) t ≤ prior (sites L n) u := by
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Cell.open_read (x := sites L n b) (hn b.val).1 (hn b.val).2.1]
  exact (hn b.val).2.1.le_leftLim htu

lemma prior_unique (hn : regular n) (hu : ring n i.val u) (ht : ring n i.val t)
    (he : prior (sites L n) u = prior (sites L n) t) : u = t := by
  rcases lt_trichotomy u t with h|h|h
  · have hle := total_le_prior (L:=L) hn h
    rw [total_jump (i:=i) hn hu,he] at hle
    omega
  · exact h
  · have hle := total_le_prior (L:=L) hn h
    rw [total_jump (i:=i) hn ht,he] at hle
    omega

lemma jump_of_rank (hn : regular n) {k : ℕ} (hk : k < total (sites L n) t) :
    ∃ u ≤ t, ∃ i : ZMod L, ring n i.val u ∧ prior (sites L n) u = k := by
  generalize he : total (sites L n) t = m at hk
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    obtain ⟨u,i,hut,hf,hu⟩ := last_jump (L:=L) hn (t:=t) (by omega)
    have ep : prior (sites L n) u = m := by
      have e : total (sites L n) u = total (sites L n) t := Finset.sum_congr rfl fun b _ => hu b
      rw [total_jump (i:=i) hn hf,he] at e
      exact Nat.succ.inj e
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl|hlt
    · exact ⟨u,hut,i,hf,ep⟩
    · obtain ⟨s,hs,es⟩ := earlier_vector L hn hf.1
      have eq : total (sites L n) s = prior (sites L n) u := Finset.sum_congr rfl fun b _ => es b
      obtain ⟨r,hr,h⟩ := ih (t:=s) (eq.trans ep) hlt
      exact ⟨r,hr.trans (hs.le.trans hut),h⟩

/-- Successive ranked columns recover the simultaneous histogram at
every physical time. -/
lemma histogram (hn : regular n) (t : Time) (b : ZMod L) :
    sites L n b t = ((Finset.range (total (sites L n) t)).filter fun k =>
      anchor (sites L n) k = b).card := by
  generalize he : total (sites L n) t = m
  induction m generalizing t with
  | zero =>
    have hle := Finset.single_le_sum (f := fun i => sites L n i t)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    change sites L n b t ≤ total (sites L n) t at hle
    simp [Nat.eq_zero_of_le_zero (hle.trans_eq he)]
  | succ m ih =>
    obtain ⟨u,i,hut,hf,hu⟩ := last_jump (L:=L) hn (t:=t) (by omega)
    have e : total (sites L n) u = total (sites L n) t := Finset.sum_congr rfl fun z _ => hu z
    rw [total_jump (i:=i) hn hf, he] at e
    have ep := Nat.succ.inj e
    obtain ⟨s,_,hs⟩ := earlier_vector L hn hf.1
    have eq : total (sites L n) s = prior (sites L n) u := Finset.sum_congr rfl fun z _ => hs z
    have ha := anchor_jump (i:=i) hn hf
    rw [ep] at ha
    rw [← hu, vector_jump (i:=i) hn hf, ← hs, ih s (eq.trans ep), Finset.range_add_one,
      Finset.filter_insert]
    by_cases hb : i = b <;> simp [ha,hb]

end TetrominoDeposition.Ring
