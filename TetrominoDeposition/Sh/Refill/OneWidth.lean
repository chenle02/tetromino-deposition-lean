/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Schedule

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {v ρ ζ b₀ : ℝ}

lemma one_width (hρ : ρ ∈ Ioo 0 (1/2))
    (hR : Regular.{u} S v ρ ζ b₀) (hP : Replace S v ρ ζ b₀)
    (hm : ∀ s : Schedule, s.v = v → s.monitor.{u} S ρ ζ b₀) :
    OneWidth.{u} S ρ ζ b₀ := by
  intro D₀ e w h₀ he hw
  have he' : e/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  obtain ⟨D,C₁,C₂,C₃,hD,h₁,h₁',h₀',h₂,h₃,h⟩ := hR D₀ (e/2) 1 h₀ he' one_pos
  obtain ⟨C,C₆,C₇,m,hC,_,_,_,hp⟩ := hP D₀ D C₁ C₂ C₃ h₀ hD h₁ h₂ h₃
  obtain ⟨δ,A,l,hδ,hA,_,hr⟩ := h (w/40) (by positivity)
  let s : Schedule := ⟨v,D₀,w,D,C₁,C₃,δ,C,C₆,C₇,hw,hD,h₀',h₁',hδ,hC⟩
  obtain ⟨q,hq,_,ha⟩ := nested_most.{u,0} hρ he.1
  obtain ⟨γ,L,k,t,hγ,hL,hk,ht,hb⟩ := hm s rfl q hq
  obtain ⟨B,c,hB,hc,hnest⟩ := ha L k hL hk
  refine ⟨γ,A+B,min 1 c,max t (max m l),hγ,by positivity,by positivity,
    ht.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨ht',hm',hl⟩ := (show t ≤ d.n ∧ m ≤ d.n ∧ l ≤ d.n by simpa only [max_le_iff] using hn)
  obtain ⟨E,hE,hE',hreg⟩ := hr Ω P N hN d hl hd
  obtain ⟨first,child,Out,hN',hae⟩ := hb Ω P N hN d ht' hd
  obtain ⟨F,hF,hF',hgood⟩ := hnest _ hd.1.1 Ω Cut P _ first child Out hN'
  let U := {ω | ¬ s.tracked S P N d ρ b₀ γ k first child ω}
  have hU : P U = 0 := ae_iff.mp hae
  refine ⟨(E ∩ F) ∩ (toMeasurable P U)ᶜ,
    (hE.inter hF).inter (measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_inter,compl_compl,compl_inter,add_mul]
    have hz : P.real (toMeasurable P U) = 0 := by rw [measureReal_def,measure_toMeasurable,hU];simp
    refine (measureReal_union_le _ _).trans ?_
    rw [hz,add_zero]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hE'.trans (relax hd.1.1 hA.le le_rfl (min_le_left _ _)))
      (hF'.trans (relax hd.1.1 hB.le le_rfl (min_le_right _ _))))
  intro ω hω o ho hq' p hw'
  have htrack : s.tracked S P N d ρ b₀ γ k first child ω :=
    by by_contra hbad; exact hω.2 (subset_toMeasurable P U hbad)
  have h₄ := hreg ω hω.1.1
  have h₅ : Most ρ d.n (e/2) (s.live S P N d o (N ω) p) := by
    apply (h₄.2 o ho hq').mono
    intro j hj hpass
    obtain ⟨ho',hl',hw''⟩ := hpass p hw'
    exact ⟨ho',hw'',hp d hm' hd _ h₄.1 o ho hq' p hw' j hj δ _ ho' hl'⟩
  apply hgood ω hω.1.2 _ _ (fun i => centre S o (radius i)) h₅
  intro j hj hlive hfail
  obtain ⟨hfirst,hchild⟩ := htrack o ho p hw' j hj hlive hfail
  exact ⟨in_mesh hd ho,hfirst,fun i hi hli _ hgap => hchild i hi hli hgap⟩

end TetrominoDeposition.Sh.Refill
