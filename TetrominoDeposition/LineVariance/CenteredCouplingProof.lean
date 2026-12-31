/-
Le Chen. A finite line query gives the same height on each sufficiently large centered
ring. Book, Chapter 5.
We adapt the coupling by common clocks in T. Sudijono, A Linear Variance Bound for Ballistic
Deposition (2026), from growing boxes to periodic rings.
-/
module

public import TetrominoDeposition.LineVariance.CenteredLaw
public import TetrominoDeposition.LineVariance.CenteredSearch

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

namespace G2

variable {L : ℕ} [NeZero L] {n : Counts} {b : Marks} {w : Set Time}
  {k m : ℕ} {x a : ℤ} {g : Mark}

lemma real_raise {d : ℤ} (hd : d ∈ footprint g) (v : Profile ℕ) :
    Cell.realStep g d (fun c => (v c : ℝ)) = (raise g d v : ℝ) := by
  obtain ⟨⟨c,hc,he⟩,hm⟩ := Cell.real_row hd (fun c => (v c : ℝ))
  obtain ⟨⟨r,hr,hf⟩,hb⟩ := raise_max g d v
  apply le_antisymm
  · rw [← he]
    simp only
    exact_mod_cast hb c hc
  · refine le_trans ?_ (hm (mem_image_of_mem _ hr))
    exact_mod_cast hf.le

omit [NeZero L] in
lemma launch_at (hL : 9 ≤ L) (H : Surface L) (hd : x-a ∈ footprint g) (v : Profile ℕ)
    (he : ∀ c ∈ readers g, H ((a+c : ℤ) : ZMod L) = (v c : ℝ)) :
    launch H ((a : ZMod L),g) x = (raise g (x-a) v : ℝ) := by
  have hw : ∀ q : Mark, Landing.width q < 9 := by decide
  have h := on_foot (a := ((a : ZMod L),g)) ((hw g).trans_le hL) hd H
  have ha : (a : ZMod L) + ((x-a : ℤ) : ZMod L) = (x : ZMod L) := by
    rw [← Int.cast_add, add_sub_cancel]
  change launch H ((a : ZMod L),g) ((a : ZMod L) + ((x-a : ℤ) : ZMod L)) =
    Cell.realStep g (x-a) (fun c => H ((a : ZMod L) + c)) at h
  rw [ha] at h
  rw [h, ← real_raise hd]
  exact Cell.reads_real _ _ hd _ _ fun c hc => by simpa only [Int.cast_add] using he c hc

/-- Induction follows the line reader. A child reads the prefix just
before the parent cover. A leaf rules out every hit in the prefix. -/
lemma answer_height (hL : 9 ≤ L) (hn : regular n) {y : ℕ}
    (hy : Answer raise n b 0 0 x w y) (hp : Prefix L n w m)
    (hd : ¬ chain n 0 k x w)
    (near : ∀ z, |z-x| ≤ 4 * (k : ℤ) → centerRep L (z : ZMod L) = z) :
    height (centeredStream L n b) m x = (y : ℝ) := by
  induction k generalizing w x y m with
  | zero => exact (hd trivial).elim
  | succ k ih =>
    cases hy with
    | leaf no =>
      rw [stabilized hn hp near (Nat.zero_le m) (fun u hu hc => (no u hu hc).elim)]
      simp [height, run]
    | @node _ _ u a g l v child =>
      have ea := near a (anchor_near l.hit k)
      have hr : ring n (centerRep L (a : ZMod L)) u := by rw [ea]; exact l.fire.1
      have hj := hp.bound u l.mem _ hr
      have hlast := stabilized (b := b) hn hp near (Nat.succ_le_of_lt hj) (by
        intro t ht hc i hi
        rcases (l.maximal t ht hc).eq_or_lt with rfl|hlt
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (rank_lt hn hi hlt))
      have he := at_jump hn b hr
      rw [ea, l.fire.2] at he
      rw [hlast, height_succ, he]
      apply launch_at hL _ l.hit
      intro c hc
      exact ih (child c hc) (prefix_open hn hr) (l.shorter hd hc)
        (fun z hz => near z (child_near l.hit hc hz))

/-- The sample-dependent depth determines a threshold for all widths. -/
lemma height_agrees (hn : good n) (b : Marks) (t : Time) :
    ∀ᶠ i : ℕ in atTop,
      coupledHeight (i+9) n b t = (lineHeight n b t 0 : ℝ) := by
  obtain ⟨k,hk⟩ := hn.2 0 t bot_le 0
  filter_upwards [eventually_ge_atTop (8 * (k+1))] with i hi
  have h := flow_answer reads_raise hn b 0 0 t 0
  have e := answer_height (L := i+9) (by omega) hn.1 h (prefix_closed _ hn.1 t) hk
    (fun z hz => rep_small (by rw [sub_zero] at hz; omega))
  simpa only [coupledHeight, lineHeight, Int.cast_zero] using e

end G2

theorem centeredCoupling.{u} : CenteredCoupling.{u} := by
  refine ⟨centeredRanks, ?_⟩
  intro μ _ Ω _ P _ N B h t
  refine ⟨fun L _ _ => centeredLaw h L t, ?_⟩
  filter_upwards [(depth_and_good h.1).2] with ω hn using G2.height_agrees hn (B ω) t

end TetrominoDeposition.LineVariance
