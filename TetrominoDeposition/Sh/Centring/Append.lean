/-
Le Chen. P:sh-chord. Appending a fresh marked film and paying for the exceptional grid
sites. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Grid
public import TetrominoDeposition.Sh.MarkReplace.Cross
public import TetrominoDeposition.Cell.FreshExtensionLoss
public import TetrominoDeposition.Cell.FreshExtensionBudget
public import TetrominoDeposition.Cell.LiftRamp

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Extension

open Graphical Cell MarkReplace
open Cell.Chord (ramp_pull tiltLoss bestValue objective)

open Cell.FreshExtension

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Mark}
  {f z : Film} {x y j : ℤ} {d s T : Time} {g : ℝ → ℝ}
  {a u o ν k X S W R θ A C m q ε η : ℝ}

def gain (u : ℝ) (x : ℤ) (d : Time) := scoreFromZero frames labels .output u x d

lemma gain_eq (u : ℝ) (x : ℤ) (d : Time) (f : Film) :
    gain u x d f = lineScore (frames f) f.val.2 x (initialWindow d) .output u := rfl

lemma gain_pos (hf : readyFilm f) (u : ℝ) (x : ℤ) (d : Time) :
    0 ≤ gain u x d f := by
  rw [gain_eq]
  exact lineScore_nonneg hf.1 hf.2

lemma append (hf : readyFilm f) (hz : readyFilm z)
    (ha : readyFilm (attachFilm d f z)) (ht : d+s = T)
    (hj : j ∈ weightsAt (frames z) (labels z) 0 s x y) (u : ℝ) :
    gain u x d f + ((j:ℝ)+u*((x:ℝ)-y)) ≤ gain u y T (attachFilm d f z) := by
  subst T
  rw [gain_eq,gain_eq]
  have hw := winning_leg hf.1 hf.2 f.val.2 (initialWindow d) x .output u
  have hl : leg (frames z) z.val.2 0 s x y u ((j:ℝ)+u*((x:ℝ)-y)) :=
    ⟨j,best_weight hz.1 bot_le hj,rfl⟩
  have h₁ := (cross_early (t:=d) hf).mpr hw
  have h₂ := (cross_early hz).mpr hl
  rw [← early_attach d f z] at h₁
  have h₃ := cross_join (s:=s) ha h₁ (by rw [excerpt,late_attach]; exact h₂)
  exact ((cross_early ha).mp h₃).to_output (v:=initialWindow (d+s)) ha.1 ha.2

def read (d T : Time) (u : ℝ) (y : ℤ) (p : Film × Film) :=
  gain u y T (stitch d p)

lemma read_law (hc : Inputs μ ρ frames labels) (d T : Time) (u : ℝ) (y : ℤ) :
    IdentDistrib (read d T u y) (gain u 0 T) (ρ.prod ρ) ρ := by
  have h := same_score hc .output u T y
  exact (ramp_pull (attach_mp hc d) h.aemeasurable_fst).trans h

lemma read_bound (hc : Inputs μ ρ frames labels) (hθ : 0 < θ) (hs : 0 < S)
    (d : Time) (R : ℝ) (y : ℤ → ℤ)
    (hi : Integrable (gain u 0 T) ρ)
    (hf : Integrable (fun f => (gain u 0 T f-m)^4) ρ)
    (hb : (∫ f, (gain u 0 T f-m)^4 ∂ρ) ≤ (C*A⁻¹*S)^4) :
    ∃ V : Film → ℝ, Integrable V ρ ∧
      (∫ f, V f ∂ρ) ≤ budget C R θ * (A⁻¹)^4*S ∧
      ∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ i : ℤ,
        Integrable (fun z => gain u (y i) T (attachFilm d f z)) ρ ∧
        ∀ M : ℝ, 0 ≤ M → 1+|(i:ℝ)| ≤ R*(1+M) →
          (∫ z, gain u (y i) T (attachFilm d f z) ∂ρ) ≤ m + θ*S*(1+M) + V f := by
  let F := fun i => read d T u (y i)
  have h₁ : ∀ i, Integrable (F i) (ρ.prod ρ) :=
    fun i => (read_law hc d T u (y i)).integrable_iff.mpr hi
  have h₂ := fun i => (read_law hc d T u (y i)).comp
    (show Measurable (fun x : ℝ => (x-m)^4) by fun_prop)
  obtain ⟨V,hv,hm,hu⟩ := allowance hθ hs R F (m:=m) (C:=C) (A:=A) h₁
    (fun i => (h₂ i).integrable_iff.mpr hf)
    (fun i => (h₂ i).integral_eq.trans_le hb)
  refine ⟨V,hv,hm,?_⟩
  filter_upwards [hu,ae_all_iff.mpr (fun i => (h₁ i).prod_right_ae)] with f h h'
  exact ⟨h.1,fun i => ⟨h' i,h.2 i⟩⟩

def failureBound (ρ : Measure Film) (s : Time) (x y : ℤ) (g : ℝ → ℝ)
    (o a S X ε q : ℝ) :=
  ∀ k : ℝ, 1 ≤ k → k ≤ X^((3:ℝ)/1000) →
    let D := tiltMissed frames labels o 0 s x y (bestValue g a s ((x:ℝ)-y) - 54*(k*S))
    NullMeasurableSet D ρ ∧ ρ.real D ≤ 4000*(1026000*k^(-1+ε))^q + X^(-10*q)

omit [IsProbabilityMeasure ρ] in
lemma extension_loss (hf : readyFilm f) (hz : ∀ᵐ z ∂ρ, readyFilm z)
    (ha : ∀ᵐ z ∂ρ, readyFilm (attachFilm d f z)) (ht : d+s = T)
    (hx : 1 ≤ X) (hs : 0 < S) (he : ε ≤ 1/2) (hq : 8000 ≤ q)
    (hl : tiltLoss g a s ((x:ℝ)-y) u ≤ S) (hb : failureBound ρ s x y g o a S X ε q) :
    LossTail ρ (fun z => gain (o+u) y T (attachFilm d f z))
      (gain (o+u) x d f + (s:ℝ)*g u) S (X^((3:ℝ)/1000)) := by
  intro k hk hk'
  have hk₁ : 1 ≤ k := by linarith only [start_large,hk]
  obtain ⟨hd,hp⟩ := hb k hk₁ hk'
  refine ⟨_,hd,hp.trans (decay hx he hq hk hk'),?_⟩
  filter_upwards [hz,ha] with z hz' ha'
  intro h
  obtain ⟨j,hj,hr⟩ := not_not.mp h
  rw [zero_add] at hj
  have hh := append hf hz' ha' ht hj (o+u)
  unfold tiltLoss objective at hl
  linarith only [hl,hr,hh,mul_le_mul_of_nonneg_right hk₁ hs.le]

lemma combine {L : ℝ} (hc : Inputs μ ρ frames labels)
    (ht : d+s = T) (hx : 1 ≤ X) (hr : start ≤ X^((3:ℝ)/1000))
    (he : ε ≤ 1/2) (hq : 8000 ≤ q) (hg : 0 ≤ g u)
    (hs : 0 < S) (hl : 0 < L) (hw : 0 < W) (hθ : 0 < θ)
    (hi : Integrable (gain (o+u) 0 T) ρ)
    (hf : Integrable (fun f => (gain (o+u) 0 T f-m)^4) ρ)
    (hb : (∫ f, (gain (o+u) 0 T f-m)^4 ∂ρ) ≤ (C*A⁻¹*S)^4)
    (y : ℤ → ℤ)
    (hy : ∀ x : ℤ, ∃ i : ℤ, |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-ν*T|/W) ∧
      tiltLoss g a s ((x:ℝ)-y i) u ≤ L ∧ failureBound ρ s x (y i) g o a L X ε q) :
    ∃ V : Film → ℝ, Integrable V ρ ∧
      (∫ f, V f ∂ρ) ≤ budget C (1+8/η) θ * (A⁻¹)^4*S ∧
      ∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ x : ℤ,
        (1-X^(-3:ℝ))*(gain (o+u) x d f + (s:ℝ)*g u) ≤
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
  have hp : 0 ≤ᵐ[ρ] fun z => gain (o+u) (y i) T (attachFilm d f z) :=
    h''.mono fun _ ho => gain_pos ho (o+u) (y i) T
  have hu' := truncate hl' hl hx hr hj hp
    (add_nonneg (gain_pos h' (o+u) x d) (mul_nonneg s.coe_nonneg hg))
  linarith only [hu',ha']

end TetrominoDeposition.Sh.Link.Centring.Extension
