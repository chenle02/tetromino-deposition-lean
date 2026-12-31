/-
Le Chen. The supremum over all radii and existence of a passing threshold. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Vector
public import TetrominoDeposition.Shells.Variables.WindowTail
public import TetrominoDeposition.Shells.Variables.Counting
public import TetrominoDeposition.Shells.Variables.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)
open Graphical (Counts)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits} {S : Scales}
  {v : ℝ} {F : Shape} {ε C : ℝ} {m : ℕ} {E : Tests}

lemma reader_exponential (h : MarkedClocks α P N B)
    (he : Supplied (P.map (Cell.stored N B)) S v F ε C m E) :
    Exponential (pairLaw (P.map (Cell.stored N B))) (reader S.B E) := by
  have := Cell.stored_prob h
  have hC : 0 < C := zero_lt_one.trans_le he.one
  refine ⟨2*C * Real.exp 1,1,by positivity,one_pos,?_⟩
  intro D _ I y hy
  let n := ⌊y⌋₊ - 1
  have hn : (n:ℝ)+1 = ⌊y⌋₊ := by
    rw [show n = ⌊y⌋₊ - 1 from rfl, Nat.cast_sub (Nat.floor_pos.mpr hy)]
    simp
  have hs : {z | ∃ j, y < value (reader S.B E) D I j z} ⊆
      {z | readBand I z ∉ ready S.B D I E n} := by
    rintro z ⟨j,hj⟩ hz
    have hl : ticket S.B E D I (readBand I z) ≤ n :=
      least_le (p := fun k => readBand I z ∈ ready S.B D I E k) hz
    apply hj.not_ge
    exact (add_le_add_left (Nat.cast_le (α := ℝ) |>.mpr hl) 1).trans
      (hn.le.trans (Nat.floor_le (by linarith)))
  apply ((measureReal_mono hs).trans (ready_tail h he D I n)).trans
  rw [← mul_assoc, mul_assoc (2*C), ← Real.exp_add, hn]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [Nat.lt_floor_add_one y]))
    (by positivity)

def Pass (H : ℝ → ℝ) (D : ℝ) (E : Tests) (z : Copies) : Prop :=
  ∀ I, readBand I z ∈ ready H D I E (ticket H E D I (readBand I z))

lemma pass_ae (h : MarkedClocks α P N B)
    (he : Supplied (P.map (Cell.stored N B)) S v F ε C m E) (D : ℝ) :
    ∀ᵐ z ∂pairLaw (P.map (Cell.stored N B)), Pass S.B D E z := by
  have := Cell.stored_prob h
  let M := pairLaw (P.map (Cell.stored N B))
  unfold Pass
  rw [ae_all_iff]
  intro I
  have hs : ∀ᵐ z ∂M, ∃ n, readBand I z ∈ ready S.B D I E n := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have ht' := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht))
    have hl := (ht'.const_mul C).const_mul (2:ℝ)
    simp only [mul_zero] at hl
    refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
    refine (measureReal_mono ?_).trans (ready_tail h he D I n)
    exact fun z hz h' => hz ⟨n,h'⟩
  filter_upwards [hs] with z hz
  exact least_spec (p := fun n => readBand I z ∈ ready S.B D I E n) hz

theorem reader_probability (h : MarkedClocks α P N B)
    (he : Supplied (P.map (Cell.stored N B)) S v F ε C m E)
    {ρ d e : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hde : d < e) :
    let M := pairLaw (P.map (Cell.stored N B))
    let U := reader S.B E
    LocalTests S.B M U ∧ Exponential M U ∧ Rare M U ρ ∧ Frequency M U ρ d e := by
  have := Cell.stored_prob h
  have hl := reader_local h he
  have hx := reader_exponential h he
  exact ⟨hl,hx,probability_bounds hl hx hρ hd hde⟩

end TetrominoDeposition.Shells.Variables
