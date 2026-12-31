/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionCombine
public import TetrominoDeposition.Cell.MeanTailClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open FreshExtension

theorem freshExtension : FreshExtension := by
  intro α hα ρ _ hc g a c ha hc' h₁ h₂
  obtain ⟨C,_,hm⟩ := meanTail.{0} α hα a c ha hc'
  refine ⟨110*start,by linarith only [start_large],?_⟩
  intro η θ hη hη' hθ
  refine ⟨max 1 (budget C (1+8/η) θ),le_max_left _ _,?_⟩
  have high : ∀ᶠ H : ℕ in atTop, 204000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,hm,extensionGrid.{0} η hη hη'] with H hH hM hG
  intro A
  have hq : 8000 ≤ momentOrder H :=
    (by norm_num : (8000:ℝ) ≤ 204000).trans (high_power hH (j:=10) (by decide))
  filter_upwards [hM,hG α hα Film ρ frames flags hc a c ha hc' h₁ h₂,
    eventually_ge_atTop (1/η),eventually_ge_atTop (1:ℝ),
    tp_grows (by norm_num : (0:ℝ) < 3) start] with X hF hY hηX hx hr
  intro T d s hT hd hs K ζ hk hz hζ h hu u ν hw hv S W F m
  obtain ⟨hi,hf,hb,_⟩ := hF T hT Film ρ frames flags hc h₁ h₂ K ζ hk hz hζ hu u hw.1
  obtain ⟨z,hy⟩ := hY T s hT hs K ζ hk hz hζ hu u ν hw hv
  have hP : h.Valid := powers_valid hH hk hz hζ
  have he : h.ε ≤ 1/2 := by linarith only [hP.room,hP.hδ]
  have ht : 1 ≤ (T:ℝ) := hT.symm ▸ hx
  have hs' : 1 ≤ (s:ℝ) := by rw [hs,mul_comm]; exact (div_le_iff₀ hη).mp hηX
  have hS : ∀ t : Time, 1 ≤ (t:ℝ) → 0 < S t := fun t h' =>
    zero_lt_one.trans_le (scale_solution hP (cell_convex hc) (cell_even hc) hw.1 h' le_rfl).1
  have hW : 0 < W := scale_width_pos hP (cell_convex hc) (cell_even hc) hw.1 ht le_rfl
  have hg : 0 ≤ g u := zero_le_one.trans (speed_bounds (cell_inputs hc) .output u).1
  obtain ⟨V,hV,hb',hp⟩ := combine (g:=g) (u:=u) (C:=C) (A:=A) (m:=m)
    (ν:=ν) (a:=a) (η:=η) hc hd hx hr he hq hg (hS T ht) (hS s hs') hW hθ hi hf hb
    (fun j => z+j*⌈widthScale h g a u s 1/4⌉) hy
  refine ⟨V,hV,hb'.trans ?_,hp⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hS T ht).le

end TetrominoDeposition.Cell
