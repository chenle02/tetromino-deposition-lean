/-
Le Chen. The test of the spatial comparison as a condition on two box words: when it does not
fail, the increments of the two runs are ordered. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SpatialOrder
public import TetrominoDeposition.Cell.SpatialWords
public import TetrominoDeposition.Cell.ComparisonLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest

variable {n : Counts} {b : Bits} {t S T : Time} {i : ℤ} {w β z ε : ℝ} {V : ℝ → ℝ}
  {k₁ k₂ : ℕ} {L₁ L₂ : List Key}

/-- Sites from which the recent launches can be reached. -/
def near (i : ℤ) (k₁ : ℕ) : Finset ℤ := Finset.Icc (i - (4*k₁+1)) (i + (4*k₁+1))

/-- Sites read by the earlier searches. -/
def wide (i : ℤ) (k₁ k₂ : ℕ) : Finset ℤ :=
  Finset.Icc (i - (4*k₁+1) - 4*k₂) (i + (4*k₁+1) + 4*k₂)

/-- The score of slope u read from a word, with the line removed. -/
def excess (W : List Letter) (u : ℝ) (y : ℤ) : ℝ := W.foldr readRow (initialLine u) y - u*y

/-- A failure: a deep search, a recent score far from the speed, or two
earlier scores far apart. -/
def Bad (i : ℤ) (k₁ k₂ : ℕ) (w β z ε S : ℝ) (V : ℝ → ℝ) (W₁ W₂ : List Letter) : Prop :=
  (∃ j ∈ ({i,i+1} : Finset ℤ), deep k₁ j W₁) ∨
  (∃ u ∈ ({w,β,z} : Finset ℝ), ∃ j ∈ ({i,i+1} : Finset ℤ), ε < |excess W₁ u j - S * V u|) ∨
  (∃ y ∈ near i k₁, deep k₂ y W₂) ∨
  ∃ u ∈ ({w,z} : Finset ℝ), ∃ y ∈ near i k₁, ε < |excess W₂ u y - excess W₂ u i|

lemma near_one {j : ℤ} (hj : j ∈ ({i,i+1} : Finset ℤ)) :
    Finset.Icc (j - 4*k₁) (j + 4*k₁) ⊆ near i k₁ := by
  intro y hy
  rw [Finset.mem_insert, Finset.mem_singleton] at hj
  rw [Finset.mem_Icc] at hy
  exact Finset.mem_Icc.2 (by omega)

lemma near_wide {y : ℤ} (hy : y ∈ near i k₁) :
    Finset.Icc (y - 4*k₂) (y + 4*k₂) ⊆ wide i k₁ k₂ := by
  intro x hx
  rw [near, Finset.mem_Icc] at hy
  rw [Finset.mem_Icc] at hx
  exact Finset.mem_Icc.2 (by omega)

/-- On success the run of either age is, at both outputs, a recent run from a
profile within ε of a line. -/
lemma straight_input (hn : good n) (hST : S ≤ T) (hTt : T ≤ t) (hε : 0 ≤ ε)
    (h₁ : schedule n (near i k₁) (t-S) t L₁) (h₂ : schedule n (wide i k₁ k₂) (t-T) (t-S) L₂)
    (hb : ¬ Bad i k₁ k₂ w β z ε S V (letters b L₁) (letters b L₂))
    {u : ℝ} (hu : u ∈ ({w,z} : Finset ℝ)) {l : Time} (hl : l = S ∨ l = T) :
    ∃ (f : Profile ℝ) (μ : ℝ), (∀ y : ℤ, |f y - u*y - μ| ≤ ε) ∧
      ∀ j ∈ ({i,i+1} : Finset ℤ), run n b t l u j =
        flow realStep n (marks b) (t-S) f t j := by
  classical
  simp only [Bad, not_or, not_exists, not_and, not_lt] at hb
  obtain ⟨b₁,_,b₃,b₄⟩ := hb
  let f₀ : Profile ℝ := flow realStep n (marks b) (t-l) (initialLine u) (t-S)
  have hlS : S ≤ l := by rcases hl with rfl|rfl; exacts [le_rfl,hST]
  have htl : t-l ≤ t-S := tsub_le_tsub_left hlS t
  have hi : i ∈ near i k₁ := Finset.mem_Icc.2 (by omega)
  have close : ∀ y ∈ near i k₁, |f₀ y - u*y - (f₀ i - u*i)| ≤ ε := by
    intro y hy
    rcases hl with rfl|rfl
    · have e : f₀ = initialLine u := flow_init reads_real hn.1 _ _ le_rfl
      rw [e]
      simp only [initialLine, sub_self, abs_zero]
      exact hε
    · have word : ∀ x ∈ near i k₁, f₀ x = (letters b L₂).foldr readRow (initialLine u) x :=
        fun x hx => flow_word hn (tsub_le_tsub_left hST t) b h₂ (near_wide hx)
          (fun g => b₃ x hx ((depth_word hn.1 b h₂ (near_wide hx)).1 g)) _
      rw [word y hy, word i hi]
      exact b₄ u hu y hy
  refine ⟨fun y => if y ∈ near i k₁ then f₀ y else u*y + (f₀ i - u*i),f₀ i - u*i,?_,?_⟩
  · intro y
    by_cases hy : y ∈ near i k₁
    · simp only [hy, ite_true]; exact close y hy
    · simp only [hy, ite_false]
      rw [show u*(y:ℝ) + (f₀ i - u*i) - u*y - (f₀ i - u*i) = 0 by ring, abs_zero]
      exact hε
  · intro j hj
    have hc : run n b t l u j = flow realStep n (marks b) (t-S) f₀ t j :=
      congrFun (flow_comp reads_real hn (marks b) (initialLine u) htl tsub_le_self) j
    rw [hc]
    refine flow_near (k:=k₁) hn tsub_le_self (marks b)
      (fun g => b₁ j hj ((depth_word hn.1 b h₁ (near_one hj)).1 g)) fun y hy => ?_
    have : y ∈ near i k₁ := near_one hj (Finset.mem_Icc.2 (by rw [abs_le] at hy; omega))
    simp only [this, ite_true]

/-- Book, Chapter 15: without a failure the increments are ordered. -/
theorem ordered_of_good (hn : good n) (hST : S ≤ T) (hTt : T ≤ t)
    (h₁ : schedule n (near i k₁) (t-S) t L₁) (h₂ : schedule n (wide i k₁ k₂) (t-T) (t-S) L₂)
    {Δ : ℝ} (hw : w < β) (hz : β < z) (hband : z - w ≤ 1) (hΔ : 1 ≤ (S:ℝ)*Δ)
    (hgap : Δ ≤ min (β-w) (z-β) * (secant V β z - secant V w β))
    (hb : ¬ Bad i k₁ k₂ w β z ((S:ℝ)*Δ/16) S V (letters b L₁) (letters b L₂))
    {l₁ l₂ : Time} (hl₁ : l₁ = S ∨ l₁ = T) (hl₂ : l₂ = S ∨ l₂ = T) :
    slopeAt n b t l₁ w i ≤ slopeAt n b t l₂ z i := by
  have hε : 0 ≤ (S:ℝ)*Δ/16 := by positivity
  obtain ⟨f,μ,hf,ef⟩ := straight_input hn hST hTt hε h₁ h₂ hb (u:=w) (by simp) hl₁
  obtain ⟨g,ν,hg,eg⟩ := straight_input hn hST hTt hε h₁ h₂ hb (u:=z) (by simp) hl₂
  simp only [Bad, not_or, not_exists, not_and, not_lt] at hb
  obtain ⟨b₁,b₂,_,_⟩ := hb
  have hi : i ∈ ({i,i+1} : Finset ℤ) := by simp
  have hi' : i+1 ∈ ({i,i+1} : Finset ℤ) := by simp
  have score : ∀ u ∈ ({w,β,z} : Finset ℝ), ∀ j ∈ ({i,i+1} : Finset ℤ),
      |flow realStep n (marks b) (t-S) (initialLine u) t j - u*j - S*V u| ≤ (S:ℝ)*Δ/16 := by
    intro u hu j hj
    rw [flow_word (k:=k₁) hn tsub_le_self b h₁ (near_one hj)
      (fun g => b₁ j hj ((depth_word hn.1 b h₁ (near_one hj)).1 g))]
    exact b₂ u hu j hj
  have p₁ : 0 < β-w := sub_pos.2 hw
  have p₂ : 0 < z-β := sub_pos.2 hz
  have gap : (S:ℝ)*((V β-V w)/(β-w)) + 4*((S:ℝ)*Δ/16)/(β-w) + 1 ≤
      S*((V z-V β)/(z-β)) - 4*((S:ℝ)*Δ/16)/(z-β) := by
    let m := min (β-w) (z-β)
    have hm : 0 < m := lt_min p₁ p₂
    have m₁ : m ≤ β-w := min_le_left _ _
    have m₂ : m ≤ z-β := min_le_right _ _
    have hS : (0:ℝ) ≤ S := S.coe_nonneg
    have hSΔ : 0 ≤ (S:ℝ)*Δ := zero_le_one.trans hΔ
    have a₁ : 4*((S:ℝ)*Δ/16)/(β-w) ≤ (S:ℝ)*Δ/4/m := by
      rw [show 4*((S:ℝ)*Δ/16) = (S:ℝ)*Δ/4 by ring]; gcongr
    have a₂ : 4*((S:ℝ)*Δ/16)/(z-β) ≤ (S:ℝ)*Δ/4/m := by
      rw [show 4*((S:ℝ)*Δ/16) = (S:ℝ)*Δ/4 by ring]; gcongr
    have a₃ : (S:ℝ)*Δ/m ≤ S*(secant V β z - secant V w β) := by
      rw [div_le_iff₀ hm]
      calc (S:ℝ)*Δ ≤ S*(m*(secant V β z - secant V w β)) := by gcongr
        _ = _ := by ring
    have a₄ : 1 ≤ (S:ℝ)*Δ/2/m := by
      rw [le_div_iff₀ hm]
      have : m ≤ 1/2 := by linarith
      linarith
    have a₅ : (S:ℝ)*Δ/m = (S:ℝ)*Δ/4/m + (S:ℝ)*Δ/4/m + (S:ℝ)*Δ/2/m := by ring
    simp only [secant] at a₃
    linarith
  have h := ordered_runs hn (tsub_le_self : t-S ≤ t) (m:=marks b) (S:=S) hw hz hf hg
    (score w (by simp) _ hi') (score β (by simp) _ hi') (score β (by simp) _ hi)
    (score z (by simp) _ hi) gap
  rw [slopeAt, slopeAt, ef _ hi, ef _ hi', eg _ hi, eg _ hi']
  exact h

end Competition

end TetrominoDeposition.Cell
