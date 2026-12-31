/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.OneWidth
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofSchedule

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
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
  obtain ⟨q,hq,_,ha⟩ := nested_most.{0,0} hρ he.1
  obtain ⟨γ,L,k,t,hγ,hL,hk,ht,hb⟩ := hm s rfl q hq
  obtain ⟨B,c,hB,hc,hnest⟩ := ha L k hL hk
  refine ⟨γ,A+B,min 1 c,max t (max m l),hγ,by positivity,by positivity,
    ht.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨ht',hm',hl⟩ := (show t ≤ d.n ∧ m ≤ d.n ∧ l ≤ d.n by simpa only [max_le_iff] using hn)
  obtain ⟨E,hE,hE',hreg⟩ := hr Ω P N hN d hl hd
  obtain ⟨μ,X,first,child,Out,hX,hN',hae⟩ := hb Ω P N hN d ht' hd
  obtain ⟨F,hF,hF',hgood⟩ := hnest _ hd.1.1 Cell.AxisZ Index μ _ first child Out hN'
  have hPX : (P.prod P).real (X ⁻¹' F)ᶜ ≤ B*d.n^(-c) := by
    rw [← preimage_compl,hX.measureReal_preimage hF.compl.nullMeasurableSet]
    exact hF'
  have hsub : ∀ᵐ x ∂P.prod P, x ∈ X ⁻¹' F →
      ∃ Y ∈ F, s.tracked S P N d ρ b₀ γ k first child x.2 Y :=
    hae.mono fun x hx h => ⟨X x,h,hx⟩
  obtain ⟨G,hG,hG',htrack⟩ := project_ae (R := fun ω =>
    ∃ Y ∈ F, s.tracked S P N d ρ b₀ γ k first child ω Y) hPX hsub
  refine ⟨E ∩ G,hE.inter hG,?_,?_⟩
  · rw [compl_inter,add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hE'.trans (relax hd.1.1 hA.le le_rfl (min_le_left _ _)))
      (hG'.trans (relax hd.1.1 hB.le le_rfl (min_le_right _ _))))
  intro ω hω o ho hq' p hw'
  obtain ⟨Y,hY,htrack'⟩ := htrack ω hω.2
  have h₄ := hreg ω hω.1
  have h₅ : Most ρ d.n (e/2) (s.live S P N d o (N ω) p) := by
    apply (h₄.2 o ho hq').imp le_rfl
    intro j hj hpass
    obtain ⟨ho',hl',hw''⟩ := hpass p hw'
    exact ⟨ho',hw'',hp d hm' hd _ h₄.1 o ho hq' p hw' j hj δ _ ho' hl'⟩
  apply hgood Y hY _ _ (fun i => coord S o (radius i)) h₅
  intro j hj hlive hfail
  obtain ⟨hfirst,hchild⟩ := htrack' o ho p hw' j hj hlive hfail
  exact ⟨in_mesh hd ho,hfirst,fun i hi hli _ hgap => hchild i hi hli hgap⟩

end TetrominoDeposition.Sh.Upright.Refill
