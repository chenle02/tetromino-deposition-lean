/-
Le Chen. P:sh-chord. Short extension estimate, simultaneous in the junction site. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Append

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Extension

open Graphical Cell MarkReplace
open Cell.Chord (base powers momentOrder Relevant heightScale widthScale
  tp_grows high_power powers_valid)

open Cell.FreshExtension

/-- Integrate over the fresh film with the original film held fixed.
The same integrable error works at every junction site. -/
theorem fresh (iteration : MarkStripIteration.{0}) :
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], Inputs μ ρ frames labels →
      ∀ o : ℝ, let g := centred (velocity ρ frames labels) o
      ∀ a κ c : ℝ, 0 < a → 0 < c → κ < chordClock μ → Margin g a κ c →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ η θ : ℝ, 0 < η → η ≤ 1 → 0 < θ →
          ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
            let A := base H
            ∀ᶠ X : ℝ in atTop, ∀ T d s : Time, (T:ℝ) = X →
              d+s = T → (s:ℝ) = η*X →
              ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
                let h := powers H K ζ
                K ∈ markUsable ρ frames labels o h a (momentOrder H) →
                ∀ u ν : ℝ, Relevant h g a u T 1 → (∀ w, g u+ν*(w-u) ≤ g w) →
                  let S := fun t : Time => heightScale h g a u t 1
                  let W := widthScale h g a u T 1
                  let F := scoreFromZero frames labels .output (o+u)
                  let m := ∫ f, F 0 T f ∂ρ
                  ∃ V : Film → ℝ, Integrable V ρ ∧
                    (∫ f, V f ∂ρ) ≤ D * (A⁻¹)^4 * S T ∧
                    ∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ x : ℤ,
                      (1-X^(-3:ℝ))*(F x d f + (s:ℝ)*g u) ≤
                        m + C*S s + θ*S T*(1+|(x:ℝ)-ν*T|/W) + V f := by
  intro μ _ hμ ρ _ hc o g a κ c ha hc' hκ hmargin
  have hv₀ : ConvexOn ℝ univ g := Track.convex (speed_convex hc .output) o
  obtain ⟨C,_,hm⟩ := mean iteration μ hμ o a κ c ha hc' hκ
  refine ⟨110*start,by linarith only [start_large],?_⟩
  intro η θ hη hη' hθ
  refine ⟨max 1 (budget C (1+8/η) θ),le_max_left _ _,?_⟩
  have high : ∀ᶠ H : ℕ in atTop, 204000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,hm,grid.{0} η hη hη'] with H hH hM hG
  intro A
  have hq : 8000 ≤ momentOrder H :=
    (by norm_num : (8000:ℝ) ≤ 204000).trans (high_power hH (j:=10) (by decide))
  filter_upwards [hM,hG μ hμ Film ρ frames labels hc o a κ c ha hc' hκ hmargin,
    eventually_ge_atTop (1/η),eventually_ge_atTop (1:ℝ),
    tp_grows (by norm_num : (0:ℝ) < 3) start] with X hF hY hηX hx hr
  intro T d s hT hd hs K ζ hk hz hζ h hu u ν hw hv S W F m
  obtain ⟨hi,hf,hb,_⟩ := hF T hT Film ρ frames labels hc hmargin K ζ hk hz hζ hu u hw.1
  obtain ⟨z,hy⟩ := hY T s hT hs K ζ hk hz hζ hu u ν hw hv
  have hP : h.Valid := powers_valid hH hk hz hζ
  have he : h.ε ≤ 1/2 := by linarith only [hP.room,hP.hδ]
  have ht : 1 ≤ (T:ℝ) := hT.symm ▸ hx
  have hs' : 1 ≤ (s:ℝ) := by rw [hs,mul_comm]; exact (div_le_iff₀ hη).mp hηX
  have hS : ∀ t : Time, 1 ≤ (t:ℝ) → 0 < S t := fun t h' =>
    zero_lt_one.trans_le (Slope.scale_solution hP hv₀ hw.1 h' le_rfl).1
  have hW : 0 < W := Slope.scale_width_pos hP hv₀ hw.1 ht le_rfl
  have hg : 0 ≤ g u := zero_le_one.trans (speed_bounds hc .output (o+u)).1
  obtain ⟨V,hV,hb',hp⟩ := combine (o:=o) (g:=g) (u:=u) (C:=C) (A:=A) (m:=m)
    (ν:=ν) (a:=a) (η:=η) hc hd hx hr he hq hg (hS T ht) (hS s hs') hW hθ hi hf hb
    (fun j => z+j*⌈widthScale h g a u s 1/4⌉) hy
  refine ⟨V,hV,hb'.trans ?_,hp⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hS T ht).le

end TetrominoDeposition.Sh.Link.Centring.Extension
