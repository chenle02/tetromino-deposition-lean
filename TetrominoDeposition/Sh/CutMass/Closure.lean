/- Le Chen. B2–B4. The late saving and assembly of L:sh-b2 through L:sh-b4. -/
module

public import TetrominoDeposition.Sh.CutMass.Mass
public import TetrominoDeposition.Sh.CutMass.Route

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

/-- V.4 and the witness bound use the same failure power γ. On their
intersection rerouting excludes every late contribution. On its complement
the total bound at exponent γ/(4p) leaves a saving γ/(4p). -/
theorem fromInputs : FromInputs.{u} := by
  intro hr hx cap read reach crude motion shell tests grad route g S hg hs C₀ c₀ hC hc
  have counts := countsBound read reach crude motion shell tests hg hs hC hc
  obtain ⟨K,hK,hreach⟩ := reach g S hg hs C₀ c₀ hC hc
  refine ⟨counts, strictLabels hx, K, zero_lt_one.trans_le hK, ?_⟩
  intro C₅ h₅
  obtain ⟨P₅,hP,hgrad⟩ := grad g S hg hs C₀ c₀ hC hc C₅ (hK.trans h₅)
  have witness := witnessBound hP hx (hreach C₅ h₅) hgrad
  have hall := total hr hx crude hg hs hC hc counts hP witness
  refine ⟨P₅,hP,witness,hall,early hr crude hg hs hC hc counts hP witness,
    ⟨P₅+1,by linarith,discarded hr cap crude hg hs hC hc hP witness⟩,?_⟩
  intro ζ hζ
  obtain ⟨ε,γ,hε,hγ,A,r,hA,hr',h₁⟩ := route g S hg hs C₀ c₀ hC hc ζ hζ
  refine ⟨γ/4,by positivity,?_,?_⟩
  · intro p hp
    obtain ⟨B,s,hB,_,h₂⟩ := witness γ hγ
    obtain ⟨M,t,hM,_,h₃⟩ := hall (2*p) (γ/(4*p)) (by linarith) (by positivity)
    obtain ⟨v,h₄⟩ := growth hP hε
    refine ⟨M*(A+B)^(2*p)⁻¹,max r (max s (max t v)),by positivity,hr'.trans (le_max_left _ _),?_⟩
    intro Ω _ P _ N hN d hn hd hlate
    simp only [max_le_iff] at hn
    obtain ⟨nr,ns,nt,nv⟩ := hn
    obtain ⟨E,hE,he,he'⟩ := h₁ Ω P N hN d nr hd hlate
    obtain ⟨F,hF,hf,hf'⟩ := h₂ Ω P N hN d ns hd
    have hu := (h₃ Ω P N hN d nt hd).2
    obtain ⟨hR,_,hD⟩ := h₄ d.n nv
    have hH : 5*Real.log (2+d.n)^P₅+5 ≤ (d.T : ℝ)^ε := by
      refine le_trans ?_ (Real.rpow_le_rpow (zero_le_one.trans hd.1) hd.2.1 hε.le)
      nlinarith only [hR,hD]
    refine restricted_mass hr hN hd (measurableSet_le measurable_const measurable_fst)
      (rare hp hd.1 hM.le (by positivity) hu (hE.inter hF).compl (combine he hf) ?_) ?_
    · exact le_of_eq (by field_simp; ring)
    · rintro ω ⟨hω,hω'⟩ o ho h
      obtain ⟨hm,hroute⟩ := he' ω hω
      exact late_exclusion hm hroute (hf' ω hω').2 hH ho h
  · refine ⟨A,r,hA,hr',?_⟩
    intro Ω _ P _ N hN d hn hd hlate
    obtain ⟨E,hE,he,he'⟩ := h₁ Ω P N hN d hn hd hlate
    have hy : y P N d.T d.A d.j d.r = P.real {ω | Vacancy.meets (N ω) d.T d.A d.right} :=
      (law hr hN hd).2.2.2.2.2.2.2
    rw [hy]
    refine ⟨le_trans ?_ (measureReal_mono (s₁ := E) ?_),measureReal_le_one⟩
    · have hh := he.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd.1 (show -γ ≤ -(γ/4) by linarith)) hA.le)
      rw [probReal_compl_eq_one_sub hE] at hh
      linarith only [hh]
    · intro ω hω
      exact route_meets (he' ω hω).1 (he' ω hω).2

end TetrominoDeposition.Sh.Cuts.Parts
