/-
Le Chen. A single permutation of the site clocks and their local mark rows. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.LocalSearch
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

/-- Exchange the upper representatives with their translates one period
to the left. The same permutation reindexes all clocks and marks. -/
def centre (M : ℕ) (z : ℤ) : ℤ :=
  if M ≤ 2*z ∧ z < M then z-M else if z < 0 ∧ -(M:ℤ) ≤ 2*z then z+M else z

lemma centre_inv (M : ℕ) : Involutive (centre M) := by
  intro z
  unfold centre
  split_ifs <;> omega

lemma centre_rep {M : ℕ} [NeZero M] {z : ℤ} (h : 2 * |z| < M) :
    centre M (rep M z) = z := by
  have hl : -(M:ℤ) < 2*z ∧ 2*z < M := by
    rcases abs_cases z with h|h <;> omega
  unfold rep
  by_cases hz : 0 ≤ z
  · rw [ZMod.val_intCast,Int.emod_eq_of_lt hz (by omega)]
    unfold centre
    split_ifs <;> omega
  · have he : (z : ZMod M) = ((z+(M:ℤ) : ℤ) : ZMod M) := by
      rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_self,add_zero]
    rw [he,ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
    unfold centre
    split_ifs <;> omega

def counters (M : ℕ) (n : Counts) : Counts := n ∘ centre M
def bits (M : ℕ) (b : Cell.Bits) : Cell.Bits := fun p => b (centre M p.1,p.2)

lemma counters_regular {n : Counts} (hn : regular n) (M : ℕ) : regular (counters M n) := by
  intro a
  obtain ⟨h₀,hm,hc,hf,hj⟩ := hn (centre M a)
  refine ⟨h₀,hm,hc,hf,fun t ht => ⟨(hj t ht).1,fun i hi => ?_⟩⟩
  exact (hj t ht).2 (centre M i) ((centre_inv M).injective.ne hi)

lemma period_near (n : Counts) (b : Cell.Bits) (x : ℤ) (k : ℕ) (M : ℕ) [NeZero M]
    (hM : 2*(x.natAbs + 4*k) < M) : Near M (counters M n) (bits M b) n b x k := by
  intro z hz
  have h : 2 * |z| < (M:ℤ) := by
    rw [abs_le] at hz
    rcases abs_cases z with hh|hh <;> omega
  simp only [SameSite,counters,comp_apply,bits,centre_rep h,and_self,implies_true]

lemma period_inputs (M : ℕ) {S : Type*} [MeasurableSpace S] {P : Measure S}
    {N : S → Counts} {B : S → Cell.Bits} {α : unitInterval}
    (h : MarkedClocks α P N B) : MarkedClocks α P (counters M ∘ N) (bits M ∘ B) := by
  have mc : Measurable (counters M) := Measurable.of_eval fun i => measurable_pi_apply _
  have mb : Measurable (bits M) := Measurable.of_eval fun p => measurable_pi_apply _
  have hi : Injective (fun p : ℤ × ℕ => (centre M p.1,p.2)) :=
    fun p q he => Prod.ext ((centre_inv M).injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
  obtain ⟨⟨hm,hr,hx,hj,hl⟩,hb,hnb,hu,hv⟩ := h
  exact ⟨⟨mc.comp hm,hr.mono fun ω hw i => hw (centre M i),
    hx.precomp (centre_inv M).injective,fun i => hj (centre M i),fun i => hl (centre M i)⟩,
    mb.comp hb,hnb.comp mc mb,hu.precomp hi,fun p => hv (centre M p.1,p.2)⟩

end TetrominoDeposition.Ring.Lift
