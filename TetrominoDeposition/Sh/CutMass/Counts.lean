/- Le Chen. B2–B4. The two estimates of L:sh-b2, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Moments
public import TetrominoDeposition.Sh.CutMass.Grid

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

variable {S : Scales} {g : ℝ → ℝ} {C₀ c₀ : ℝ}

lemma countsBound (reader : PairReader) (reach : Reach.{u}) (crude : Crude.{u})
    (early : EarlyMotion.{u}) (shell : ShellCover.{u}) (tests : TestedCounts.{u})
    (hg : Speed.{u} g) (hs : S.Physical g) (hC : 2 ≤ C₀) (hc : 0 < c₀) :
    CountsBound.{u} S C₀ c₀ := by
  intro D hD
  have read : ∀ d : Data, d.Readable D := fun d => reader d (slack d D)
  have exclude : ∀ ε J : ℝ, 0 < ε → 0 < J → Uniform.{u} S C₀ c₀ fun C _ _ P N d =>
      d.a ≤ eta S * ε / 2 →
        P.real {ω | ∃ ix ∈ d.pairs D (N ω), (ix.1 : ℝ) ≤ d.n ^ (1-ε)} ≤ C * d.n ^ (-J) := by
    intro ε J hε hJ
    obtain ⟨A,r,hA,hr,h⟩ := early g S hg hs C₀ c₀ hC hc D ε J hD hε hJ
    refine ⟨A,r,hA,hr,?_⟩
    intro Ω _ P _ N hN d hn hd ha
    obtain ⟨_,_,hb,E,_,hE,hω⟩ := h Ω P N hN d hn hd ha
    refine le_trans (measureReal_mono ?_) hE
    rintro ω ⟨ix,hi,ht⟩ hmem
    exact earlyExclusion hd hb (hω ω hmem) ix hi ht
  refine ⟨fun d _ => read d, ?_, exclude⟩
  intro p ε hp hε
  let d₂ := min (ε/4) (1/4)
  let d₁ := d₂/2
  have hd₂ : 0 < d₂ := by unfold d₂; positivity
  have hd₁ : 0 < d₁ := by unfold d₁; positivity
  have hlt : d₁ < d₂ := half_lt_self hd₂
  have hlt' : d₂ < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hε' : 2*d₂ ≤ ε := by linarith [show d₂ ≤ ε/4 from min_le_left _ _]
  let J := (4*C₀)*(2*p)
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨A,r,hA,hr,h₁⟩ := exclude (1/2) J (by norm_num) hJ
  obtain ⟨C₅,h₅,hreach⟩ := reach g S hg hs C₀ c₀ hC hc
  obtain ⟨B,s,hB,_,h₂⟩ := hreach C₅ le_rfl J hJ
  obtain ⟨K,hK,H,t,hH,_,h₃⟩ :=
    shell g S hg hs C₀ c₀ hC hc C₅ D d₁ d₂ J h₅ hD hd₁ hlt hlt' hJ
  obtain ⟨M,v,hM,_,h₄⟩ :=
    tests g S hg hs C₀ c₀ hC hc C₅ d₁ d₂ K p J h₅ hd₁ hlt hlt' hK hp hJ
  obtain ⟨R,w,hR,_,h₅'⟩ := crude g S hg hs C₀ c₀ hC hc (2*p) (by linarith)
  refine ⟨2*M + R * (A+B+(H+M)) ^ (2*p)⁻¹, max r (max s (max t (max v w))),
    by positivity, hr.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ N hN d hn hd
  simp only [max_le_iff] at hn
  obtain ⟨nr,ns,nt,nv,nw⟩ := hn
  obtain ⟨E,hE,hE',he⟩ := avoid (h₁ Ω P N hN d nr hd (by linarith [hd.2.2.2.1.2]))
  obtain ⟨F,hF,hF',hf⟩ := h₂ Ω P N hN d ns hd
  obtain ⟨hI,U,hU,hU',hu⟩ := h₃ Ω P N hN d nt hd
  obtain ⟨G,_,⟨V,hV,hV',hv⟩,hz⟩ := h₄ Ω P N hN d nv hd
  have hx := polynomial hd (by decide : 2 ≤ 4) hR.le ((h₅' Ω P N hN d nw hd).1 D hD)
  have hexc := rare hp hd.1 hR.le (by positivity) hx
    ((hE.inter hF).inter (hU.inter hV)).compl
    (combine (combine hE' hF') (combine hU' hV'))
    (show 4*C₀ - J / (2*p) ≤ ε by
      unfold J
      rw [mul_div_cancel_right₀ _ (by positivity), sub_self]
      exact hε.le)
  let I := levels d.n d₁ d₂
  let f := fun ω j ix => CentreEvent S d (N ω) (g 0) K j ix
  let k := fun ω j ix => ω ∈ G j (centre S (radius j) ix)
  let Z := fun j ω => (((band d C₅).filter fun ix => f ω j ix ∧ k ω j ix).card : ℝ)
  have hZ : ∀ j ∈ I, Bound P (Z j) p (M * d.n ^ ε) := by
    intro j hj
    exact ⟨(hz j hj).1, (hz j hj).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd.1 hε') hM.le)⟩
  have hsum := sum_bound hI hp hZ
  rw [← mul_assoc] at hsum
  refine split_bound hp hx hsum hexc ?_
  intro ω
  rw [Finset.sum_apply]
  refine ⟨ENNReal.toReal_nonneg, mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _), ?_⟩
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  obtain ⟨hm,hr'⟩ := hf ω h₂
  obtain ⟨_,_,hfin⟩ := read d
  exact gridBound hI (f ω) (k ω) (hfin _ hm).1 (inBand hm hr' (he ω h₁))
    (hu ω h₃) (hv ω h₄)

end TetrominoDeposition.Sh.Cuts.Parts
