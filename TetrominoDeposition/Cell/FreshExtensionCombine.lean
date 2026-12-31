/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionFailure
public import TetrominoDeposition.Cell.FreshExtensionLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {f z : Film} {x y j : ℤ} {d s T : Time} {g : ℝ → ℝ}
  {a u ν k X S W R θ A C m q ε η : ℝ}

lemma combine {L : ℝ} (hc : MarkedClocks α ρ frames flags)
    (ht : d+s = T) (hx : 1 ≤ X) (hr : start ≤ X^((3:ℝ)/1000))
    (he : ε ≤ 1/2) (hq : 8000 ≤ q) (hg : 0 ≤ g u)
    (hs : 0 < S) (hl : 0 < L) (hw : 0 < W) (hθ : 0 < θ)
    (hi : Integrable (gain u 0 T) ρ)
    (hf : Integrable (fun f => (gain u 0 T f-m)^4) ρ)
    (hb : (∫ f, (gain u 0 T f-m)^4 ∂ρ) ≤ (C*A⁻¹*S)^4)
    (y : ℤ → ℤ)
    (hy : ∀ x : ℤ, ∃ i : ℤ, |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-ν*T|/W) ∧
      tiltLoss g a s ((x:ℝ)-y i) u ≤ L ∧ failureBound ρ s x (y i) g a L X ε q) :
    ∃ V : Film → ℝ, Integrable V ρ ∧
      (∫ f, V f ∂ρ) ≤ budget C (1+8/η) θ * (A⁻¹)^4*S ∧
      ∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ x : ℤ,
        (1-X^(-3:ℝ))*(gain u x d f + (s:ℝ)*g u) ≤
          m + (110*start)*L + θ*S*(1+|(x:ℝ)-ν*T|/W) + V f := by
  obtain ⟨V,hv,hm,hu⟩ := read_bound hc hθ hs d (1+8/η) y hi hf hb
  refine ⟨V,hv,hm,?_⟩
  have hz := film_ready hc
  have ha := Measure.ae_ae_of_ae_prod ((attach_mp hc d).quasiMeasurePreserving.ae hz)
  filter_upwards [hu,hz,ha] with f h h' h''
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨i,hi',hh,hb'⟩ := hy x
  have hm' : 0 ≤ |(x:ℝ)-ν*T|/W := by positivity
  obtain ⟨hj,hj'⟩ := h.2 i
  have ha' := hj' _ hm' (by linarith only [hm',hi'])
  have hl' := extension_loss h' hz h'' ht hx hl he hq hh hb'
  have hp : 0 ≤ᵐ[ρ] fun z => gain u (y i) T (attachFilm d f z) :=
    h''.mono fun _ ho => gain_pos ho u (y i) T
  have hu' := truncate hl' hl hx hr hj hp
    (add_nonneg (gain_pos h' u x d) (mul_nonneg s.coe_nonneg hg))
  linarith only [hu',ha']

end FreshExtension

end TetrominoDeposition.Cell
