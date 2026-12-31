/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Choose the witness constant first, then the
cylinder and both connection bounds. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofShort
public import TetrominoDeposition.Sh.UprightRefillProofLong
public import TetrominoDeposition.Sh.UprightRefillProofSample

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ Copies)
open Films (Accepted Sees Success)
variable {U : Variables.Readers} {G : ℝ → Set Copies} {θ Z : ℝ} {S : Scales}
  {v ρ D₀ D C₁ A L δ ε δ₁ δ₂ n : ℝ} {j : ℕ}

def Controls (U : Variables.Readers) (G : ℝ → Set Copies) (S : Scales)
    (θ Z v ρ D₀ D C₁ A L δ ε δ₁ δ₂ n : ℝ) : Prop :=
  ∀ j ∈ scales ρ n, ∀ x : Copies, Accepted U G θ Z j x →
    let r := radius j
    Swaps.LongPaths x.1 none v r (S.W r) (S.B r) 60 D₀ C₁ δ ε (n^(8:ℝ)) ∧
    Swaps.Connections x.1 none v r (S.W r) (S.B r) 60 (D+2) 1 A δ₁ 1 ∧
    Swaps.BoundedPaths x.1 none v r (S.W r) (S.B r) 60 (D+2) A L δ₂ 1

lemma ordinary {P : AxisZ → ZeroOption → ℝ → ℝ → ℝ → Prop}
    (hh : Variables.OnGood S.B U G θ Z (1-ρ/2) (1-ρ/4) n P)
    (hρ : ρ ∈ Ioo 0 (1/2)) (hn : 1 ≤ n) (hj : j ∈ scales ρ n)
    {x : Copies} (hx : Accepted U G θ Z j x) :
    P x.1 none (radius j) (S.W (radius j)) (S.B (radius j)) := by
  obtain ⟨hl,hu⟩ := (Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4)
    (by linarith [hρ.2]) (by linarith [hρ.1]) hn j).mp hj
  exact hh 1 le_rfl j hl hu x hx.1 hx.2 [] (by simp) true none

lemma constants (hρ : ρ ∈ Ioo 0 (1/2)) (hZ : 1 ≤ Z) (hd : 1 ≤ D₀)
    (hp : Swaps.PathBounds S.B v U G θ (1-ρ/2) (1-ρ/4) 8) :
    ∃ D C₁ A L : ℝ, 30 ≤ D ∧ 1 ≤ C₁ ∧ C₁+4 ≤ D ∧ D₀+4 ≤ D ∧ 1 ≤ A ∧ 1 ≤ L ∧
      ∀ ε, 0 < ε → ∃ δ δ₁ δ₂, 0 < δ ∧ ∀ᶠ n in atTop,
        Controls U G S θ Z v ρ D₀ D C₁ A L δ ε δ₁ δ₂ n := by
  obtain ⟨C,k,hC,hb⟩ := hp Z 60 1 hZ (by norm_num) one_pos
  let poly := fun K M : ℝ => C * (1+K+M)^k
  have hp1 {K M : ℝ} (hK : 1 ≤ K) (hM : 1 ≤ M) : 1 ≤ poly K M :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  let C₁ := poly D₀ 1
  let D := max 30 (max (C₁+4) (D₀+4))
  have hD : 30 ≤ D := le_max_left _ _
  have hd' : 1 ≤ D+2 := by linarith
  let A := poly (D+2) 1
  let L := poly (D+2) A
  have hA : 1 ≤ A := hp1 hd' le_rfl
  refine ⟨D,C₁,A,L,hD,hp1 hd le_rfl,le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_right _ _),hA,hp1 hd' hA,fun ε he => ?_⟩
  obtain ⟨δ,hδ,hl,-⟩ := hb D₀ 1 hd le_rfl ε he
  obtain ⟨δ₁,-,hc,-⟩ := hb (D+2) 1 hd' le_rfl 1 one_pos
  obtain ⟨δ₂,-,hs,-⟩ := hb (D+2) A hd' hA 1 one_pos
  refine ⟨δ,δ₁,δ₂,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1,hl,hc,hs] with n hn h1 h2 h3
  intro j hj x hx
  exact ⟨(ordinary h1 hρ hn hj hx).2.2,(ordinary h2 hρ hn hj hx).2.1,
    (ordinary h3 hρ hn hj hx).1⟩

end TetrominoDeposition.Sh.Upright.Refill
