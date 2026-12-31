/-
Le Chen. P:sh-chord B2. Fast paths into a box ending at the origin. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Offers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M D C L c p σ ρ b ε η d δ A H u a : ℝ} {k : ℕ} {t : Time}

open Boxes

theorem quick (hf : FastBoxes μ P N B v) (hd : 0 < d) (hd' : d < 1) (hη : 0 < η) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      let M := scale μ P N B v T r
      AtLeast P (1-η) fun ω =>
        Offer (N ω) (B ω) (chordTime μ r) v M r 1 (1-d/16) H := by
  let ρ := d/32
  let H := 1 + 2/η
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hu : ρ < 1/16 := by unfold ρ; linarith
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨ha,hb⟩ := hf ρ ρ H hρ hu hρ (by linarith) hH
  refine ⟨H,hH',?_⟩
  filter_upwards [hb 1 one_pos,eventually_ge_atTop 1] with r hr hr'
  intro T hT
  let M := scale μ P N B v T r
  let z := -(⌊ρ*r⌋₊:ℤ)
  let V := box μ N B v M r ρ ρ H z
  have hp : P.real {ω | V ω = -H} ≤ 1 - (1-η) := by
    refine (hr T hT z).2.trans ?_
    rw [div_le_iff₀ hH']
    unfold H
    field_simp
    nlinarith
  have hr0 := zero_lt_one.trans_le hr'
  have hM : 0 < M := zero_lt_one.trans_le (scale_one hr')
  have hsmall : ρ*r ≤ r := mul_le_of_le_one_left hr0.le (by linarith)
  have hfl : (⌊ρ*r⌋₊:ℤ) ≤ ⌊r⌋₊ := by exact_mod_cast Nat.floor_mono hsmall
  refine AtLeast.of_outer hp ?_
  filter_upwards [(ha r T hr' hT z).1] with ω hω
  intro hn
  have hmin : -H ≤ V ω := hω.2 (.inl rfl)
  rcases hω.1 with hz | ⟨y,⟨h1,h2⟩,x,q,hx,hq,he⟩
  · exact (hn hz).elim
  unfold z at h1 h2
  have hy : -(ρ*r) ≤ (y:ℝ) := by
    have h' : -(⌊ρ*r⌋₊:ℝ) ≤ (y:ℝ) := by exact_mod_cast h1
    exact (neg_le_neg (Nat.floor_le (by positivity))).trans h'
  refine ⟨x,y,q,Finset.mem_Icc.mpr (by omega),?_,?_,hq,?_⟩
  · rw [one_mul]
    exact_mod_cast (show y ≤ 0 by omega)
  · unfold ρ at hy hx
    linarith
  · change V ω = ((q:ℝ) - r*v)/M at he
    rw [he] at hmin
    linarith [(le_div_iff₀ hM).mp hmin]

end TetrominoDeposition.Sh.ChordEdge.Joining
