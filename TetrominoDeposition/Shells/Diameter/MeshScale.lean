/-
Le Chen. The mesh covers the slab with pieces long enough for the interval bound. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.MeshCount
public import TetrominoDeposition.Shells.Diameter.MeshWidth
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {M d s : ℝ}

lemma MeshReady.scale (hr : MeshReady S M d) (h : S.Physical v)
    (hd : d ∈ Ioo (0:ℝ) (min S.a (1/4))) (hs : S.t₀ ≤ s) :
    ∃ L : ℝ, s ≤ L ∧ meshCount S M d*L = s*M ∧
      M^d*S.W s + 2*(M^(eta S d)*S.W L) ≤ M^(-meshExponent S d)*S.W (s*M) := by
  obtain ⟨hn,hp,_,hu⟩ := hr.count h hd
  have hs₀ := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have ht := le_mul_of_one_le_right hs₀.le hr.base
  have ht₀ := hs₀.trans_le ht
  have hn' : 1 ≤ (meshCount S M d:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  let L := s*M/(meshCount S M d:ℝ)
  have hl : s ≤ L := (le_div_iff₀ hn₀).mpr (mul_le_mul_of_nonneg_left hu hs₀.le)
  have hl' : L ≤ s*M := div_le_self ht₀.le hn'
  have h₁ := mesh_width (α := 1) h hs ht hr.base
    (by rw [Real.rpow_one,mul_div_cancel_left₀ _ hs₀.ne']) hr.cut
  have h₂ := mesh_width (α := cutExponent S d/4) h (hs.trans hl) hl' hr.base
    (by unfold L; rw [div_div_cancel₀ ht₀.ne']; exact hp) hr.piece
  exact ⟨L,hl,mul_div_cancel₀ _ hn₀.ne',by linarith only [h₁,h₂]⟩

end TetrominoDeposition.Shells.Diameter
