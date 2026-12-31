/-
Le Chen. Assembly of the ring estimates at the matching scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleAssembly.Match
public import TetrominoDeposition.Ring.ScaleAssembly.Experiments

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open ScaleAssembly

/-- Row 7D of T:rc-scales. Transfer the entire velocity function so
the same inverse equation and ordered speed chain hold on each space. -/
theorem scaleAssembly.{u} : ScaleAssembly.{u} := by
  intro cm common rates velocity α ha B t₀ a R hr noise Ω _ P _ N M hm v hinv gaps poisson fixed
  obtain ⟨Lv, cv, Cv, hv, hV, g⟩ := gaps
  obtain ⟨L₁, s, ε, k, K, h6, hs, he, hk, hK, wv, obs⟩ :=
    observations common rates ha hr.1 hv hV poisson fixed
  obtain ⟨S, L₂, hS, sel⟩ := select_matches cm hr noise hs he
  have h0 := hs.trans hS
  refine ⟨⟨Ω, inferInstance, P, inferInstance, N, M, hm⟩, max L₁ (max L₂ Lv), S, k, K,
    h6.trans (le_max_left _ _), hr.1.trans h0, hk, hK, fun t h => hr.2.2.2.1 t (h0.trans h),
    hr.2.2.2.2.1.mono (Set.Ici_subset_Ici.mpr h0), ?_⟩
  intro L _ hL μ l γ small large
  obtain ⟨h1, hrest⟩ := max_le_iff.mp hL
  obtain ⟨h2, h3⟩ := max_le_iff.mp hrest
  obtain ⟨T, ht, hw, hb, hsmall, hgap⟩ := sel L h2
  obtain ⟨σ₂, stat, p, f, exp⟩ := obs L h1 S T hS ht hw hsmall
  refine ⟨T, σ₂, ht, hw, hb, ?_, stat, p, f, exp⟩
  intro W _ Q _ N' M' hm'
  have eq := (velocity α Ω P N M hm).1 W Q N' M' hm'
  dsimp only
  rw [eq]
  obtain ⟨hg, heq⟩ := hgap v hinv
  obtain ⟨lo, mid, hi⟩ := g L h3
  exact ⟨fun t h => hinv t (h0.trans h), heq, (mul_le_mul_of_nonneg_right wv.1 hg.le).trans lo,
    mid, hi.trans (mul_le_mul_of_nonneg_right wv.2 hg.le)⟩

end TetrominoDeposition.Ring
