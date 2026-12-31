/-
Le Chen. Bounds uniform in all fixed lists and independent prices. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.AtCut
public import TetrominoDeposition.Shells.Diameter.Control
public import TetrominoDeposition.Shells.Diameter.Mesh
public import TetrominoDeposition.Shells.Diameter.Estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

lemma Data.family (hK : 1 ≤ K) : Family D.μ D.S K := by
  intro J hJ d hd
  obtain ⟨C⟩ := D.has_choice
  let A := 1+24/C.p
  have hp := C.p_pos
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA₀ := zero_lt_one.trans_le hA
  have hA' : A ≤ 1+4*A := by linarith only [hA]
  have hl := loss_ge hJ
  obtain ⟨_,_,_,he,_⟩ := power_pos D.physical hd
  refine ⟨1+4*A,C.t₀,hA.trans hA',C.t_ge,?_⟩
  filter_upwards [C.large hd hJ K,D.control hK hJ he hl,D.mesh hd hA] with M hM ho hm
  intro s hs hg a n l hfit
  have h := hM s hs
  have hM₁ : 1 ≤ M := by linarith only [h.allow.base]
  have ht := mul_pos (zero_lt_one.trans_le (D.physical.t₀_ge.trans h.threshold)) h.positive
  have hc := ho s h.threshold hg a n l hfit
  have hcut (c : Layer) (h₁ : c ∈ Icc (before a) (after (a+s*M))) (h₂ : IsLayer none c)
      (r : Fin n → ℝ) :
      D.law.real {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)} ≤
        A*M^(-cutExponent D.S d) :=
    at_cut D hd hJ h h₁ h₂ hfit r none (hc r)
  have hw := Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg (mesh_pos D.physical hd).2)
  have hpos (e : ℝ) := mul_nonneg (hA₀.le.trans hA') (Real.rpow_nonneg h.positive.le e)
  refine ⟨D.uniform (hits_joint _ _ _ _) (hpos _) ?_,
    D.uniform (wide_joint _ _ _ _ _) (hpos _) ?_,?_⟩
  · rintro ⟨r,z⟩
    exact (at_cut D hd hJ h (start_layer a ht) (.inl rfl) hfit r (some z) (hc r)).trans
      (mul_le_mul hA' hw (Real.rpow_nonneg h.positive.le _) (hA₀.le.trans hA'))
  · intro r
    exact hm s h.threshold a n l r
      ((hc r).trans (Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg hl)))
      (fun c h₁ h₂ => hcut c h₁ h₂ r)
  · intro c h₁ h₂
    exact D.uniform (wide_at_joint _ _ _ _ _ _) (hpos _) fun r =>
      (hcut c h₁ h₂ r).trans (mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg h.positive.le _))

end TetrominoDeposition.Shells.Diameter
