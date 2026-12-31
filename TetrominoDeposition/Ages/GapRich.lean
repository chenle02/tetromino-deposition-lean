/-
Le Chen. A high-reward passage of either prescribed weak sign. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRichLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace GapSetup

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap ε : ℝ}

lemma rich_at (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → ∀ a : ℝ, 0 ≤ a → ∀ pos : Bool,
      X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*X.width 0 (1/8) cap t ∧
        |(y:ℝ)| ≤ A*X.width 0 (1/8) cap t ∧ (if pos then y ≤ x else x ≤ y) ∧
        ∃ q, X.HasScore a t 0 x y ω q ∧ t*X.speed 0-ε*X.envelope 0 (1/8) t ≤ q}ᶜ ≤ ε := by
  obtain ⟨A,p,hA,hp,hpiece⟩ := G.rich_piece he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (show 1-p/2 < 1 by linarith)
  have hn' : 1 ≤ 5*(n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨(5*(n:ℝ)+1)*A,one_le_mul_of_one_le_of_one_le hn' hA,?_⟩
  intro t ht a ha pos
  have hW := one_le_mul_of_one_le_of_one_le hA (G.W_one ht)
  have h := gap_confined_at G.line G.kernel ha (zero_le_one.trans ht) hW (hpiece t ht) n pos
  simpa only [mul_assoc] using h.trans hn.le

lemma rich (G : X.GapSetup ν cap) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → ∀ pos : Bool,
      X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*X.width 0 (1/8) cap t ∧
        |(y:ℝ)| ≤ A*X.width 0 (1/8) cap t ∧ (if pos then y ≤ x else x ≤ y) ∧
        ∃ q, X.HasScore 0 t 0 x y ω q ∧ t*X.speed 0-ε*X.envelope 0 (1/8) t ≤ q}ᶜ ≤ ε := by
  obtain ⟨A,hA,h⟩ := G.rich_at he
  exact ⟨A,hA,fun t ht => h t ht 0 le_rfl⟩

end GapSetup

end TetrominoDeposition.Ages.Diagram
