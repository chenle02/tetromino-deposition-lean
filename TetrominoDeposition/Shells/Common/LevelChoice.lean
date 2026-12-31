/-
Le Chen. Select the height after the real centre is fixed. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.LevelTest
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)
  {b W B m C A d δ ξ u y K L : ℝ} {k : ℕ}

lemma success_law (u b W y : ℝ) :
    ∃ E : ℝ → Set AxisZ, (∀ x, 0 < x → Reads (Reaches (D.v 0) u b W x y) (E x)) ∧
      AntitoneOn (fun x => D.μ.real (E x)) (Ioi 0) := by
  choose F hF using fun (x : ℝ) (hx : 0 < x) => Transfers.success_reads
    (a := u) (b := u+b) (r := W) (y := y) D.speed hx
  let E (x : ℝ) := if hx : 0 < x then F x hx else ∅
  have he (x : ℝ) (hx : 0 < x) : Reads (Reaches (D.v 0) u b W x y) (E x) := by
    rw [show E x = F x hx by exact dite_eq_left hx]
    exact hF x hx
  refine ⟨E,he,?_⟩
  intro x hx z hz hxz
  apply D.compare (he z hz).1 (he x hx).1
  intro X hX h
  obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := ((he z hz).2 _ hX).mp h
  exact ((he x hx).2 _ hX).mpr ⟨p,hp,h₁,h₂,h₃,hxz.trans h₄⟩

def RuleLevel (A C d m δ : ℝ) (k : ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ p : ℝ → ℝ, AntitoneOn p (Ioi 0) →
    p (C*B) ≤ δ/20000 → Real.exp (-A*k) ≤ p (Real.sqrt ((k:ℝ)/d)*B) →
    ∃ x, 2*m*B ≤ x ∧ x ≤ Real.sqrt ((k:ℝ)/d)*B ∧
      10000*(p (x-m*B))^2 ≤ δ*p x

lemma choose_at (hk : RuleLevel A C d m δ k)
    (hb : 0 < b) (hw : 4 ≤ W) (hB : 0 < B) (hm : 1 ≤ m)
    (hδ : 0 < δ) (he : 2*δ ≤ ξ/2) (hs : 0 < Real.sqrt ((k:ℝ)/d)*B)
    (hl : Real.sqrt ((k:ℝ)/d)*B ≤ L) (hC : 0 < C)
    (hK : K⁻¹ ≤ Real.exp (-A*k))
    (ht : ∀ E, Reads (Reaches (D.v 0) u b W (C*B) y) E → D.μ.real E ≤ δ/20000)
    (hg : ∀ E, Reads (Reaches (D.v 0) u b W (Real.sqrt ((k:ℝ)/d)*B) y) E →
      Real.exp (-A*k) ≤ D.μ.real E)
    (hp : D.P.real {ω | ¬ Limits (D.v 0) u b y W L (D.f ω)} ≤ δ*Real.exp (-A*k)) :
    ∃ h, 2*m*B ≤ h ∧ h ≤ L ∧ Fit D.μ (D.v 0) B W m ξ K u y b L h := by
  obtain ⟨E,hE,hanti⟩ := success_law D u b W y
  have hlow := hg _ (hE _ hs)
  obtain ⟨h,h₀,h₁,h₂⟩ := hk B hB _ hanti (ht _ (hE _ (mul_pos hC hB))) hlow
  have hmB := mul_pos (zero_lt_one.trans_le hm) hB
  have hx : 0 < h-m*B := by linarith only [hmB,h₀]
  have hh : 0 < h := by linarith only [hmB,hx]
  have ha := hlow.trans (hanti hh hs h₁)
  exact ⟨h,h₀,h₁.trans hl,relative_failure D hb hw hx (hs.trans_le hl) he (hE _ hh)
    (hE _ hx) (hK.trans ha) h₂ (hp.trans (mul_le_mul_of_nonneg_left ha hδ.le))⟩

end TetrominoDeposition.Shells.Common
