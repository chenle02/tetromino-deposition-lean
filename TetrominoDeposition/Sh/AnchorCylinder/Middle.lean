/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Cover

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

open LocalPrice
variable {m f : Counts} {s t u : Layer} {K w : ℝ}

/-- Required placement of the observation, two bands and middle piece. -/
structure Frame (L R : Weights) (s t u : Layer) (a b : ℝ) : Prop where
  endTime : t ≤ post 0
  obs : IsLayer none u
  obsIn : u ∈ Icc (before a) (after (a+b))
  left : ∀ i : Fin L.1, IsLayer none (face L i) ∧ face L i ∈ Icc s (before a)
  right : ∀ i : Fin R.1, IsLayer none (face R i) ∧ face R i ∈ Icc (after (a+b)) t

lemma shared {i : Index L R} {k : ℕ} {e : Fin k → ℤ × ℤ} {π : Fin k → ℝ}
    (hf : Frame L R s t u a b) (ha : a ≤ 0) (hb : a+b ≤ 0)
    (hs : Splice n m f a (a+b)) (hl : lists (pairPrices L R m I a b i) e π)
    (he : ¬ Wide f a b h w e π)
    (hp : Eligible n s t a b h I L R p) (hq : Eligible n s t a b h I L R q)
    (hp' : both L R p i) (hq' : both L R q i) :
    |(p.site u:ℝ)-q.site u| ≤ w := by
  obtain ⟨hx,h₁,h₂⟩ := hf.left i.1
  obtain ⟨hy,h₄,h₅⟩ := hf.right i.2
  have h₃ := hf.obsIn.1.trans hf.obsIn.2
  obtain ⟨x,hxp,hx'⟩ := visit_near hp hs ha hb hl hp' hx hy h₁ h₂ h₃ h₄ h₅ hf.endTime
  obtain ⟨y,hyq,hy'⟩ := visit_near hq hs ha hb hl hq' hx hy h₁ h₂ h₃ h₄ h₅ hf.endTime
  rw [← hx' u hf.obsIn,← hy' u hf.obsIn]
  by_contra! hw
  refine he ⟨x,y,u,hxp,hyq,?_,?_,hw⟩
  · obtain ⟨_,_,hc,_⟩ := hxp
    exact on_path hc.1 hf.obs hf.obsIn
  · obtain ⟨_,_,hc,_⟩ := hyq
    exact on_path hc.1 hf.obs hf.obsIn

variable {S : Scales} {D δ : ℝ}

/-- Fixed-exterior part of Chapter 20. K is a mass cutoff, fixed before the requested separation
ρ. Neither the event nor its probability estimate selects a midpoint path before the middle
clocks. -/
theorem middle_section (hp : AnchorPanel.PairLayers.{u} S) (hD : 1 ≤ D)
    (hK : 0 < K) (hδ : 0 < δ) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ M : ℕ in atTop, ∀ᶠ b : ℝ in atTop, ∀ a : ℝ, a+b ≤ 0 →
      ∀ (z : ℤ) (I : Set ℤ), I.Finite → I ⊆ siteWindow z (D*S.W b) →
      ∀ (m : Counts) (L R : Weights) (s t u : Layer), Frame L R s t u a b →
        (∀ i, 0 ≤ wt L R i) → (∑ i, wt L R i) ≤ K*K →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∃ F : Set Ω, MeasurableSet F ∧ P.real F ≤ δ ∧
          ∀ ω ∉ F, ∀ n, Splice n m (N ω) a (a+b) →
            Interior.Covered ⌈2*K*K⌉₊ (2*(ρ*S.W b))
              (sites n s t u a b ((M:ℝ)^(-(1:ℝ)/2)*S.B b) I L R) := by
  intro ρ hρ
  filter_upwards [hp D hD ρ (δ/(2*K*K)) hρ (by positivity)] with M hM
  filter_upwards [hM,eventually_ge_atTop (0:ℝ)] with b hB hb
  intro a ha z I hI hw m L R s t u hf hpos hmass Ω _ P _ N hN
  let H := (M:ℝ)^(-(1:ℝ)/2)*S.B b
  have hbad (i : Index L R) : ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ δ/(2*K*K) ∧
      ∀ ω ∉ E, ∀ n, Splice n m (N ω) a (a+b) →
        ∀ p q, Eligible n s t a b H I L R p → Eligible n s t a b H I L R q →
          both L R p i → both L R q i → |(p.site u:ℝ)-q.site u| ≤ ρ*S.W b := by
    obtain ⟨k,e,π,hi,hl⟩ := link_list hI m (face L i.1) (face R i.2)
      (before a) (after (a+b)) (site L i.1) (site R i.2)
    obtain ⟨E,hE,hr,he⟩ := hB a ha z k e (fun j => ⟨hw (hi j).1,hw (hi j).2⟩)
    refine ⟨_,(measurable_const.prodMk hN.1) hE,(he Ω P N hN).1 π,?_⟩
    intro ω hω n hs p q
    exact shared hf (by linarith) ha hs hl (mt (hr _ hs.2.2.1 π).mpr hω)
  choose E hm he hg using hbad
  obtain ⟨F,hF,hu,hgood⟩ := discard_of_total hpos hmass hK hδ E hm he
  refine ⟨F,hF,hu,?_⟩
  intro ω hω n hs
  exact charge hpos hmass (fun i => ω ∈ E i) (hgood ω hω) (fun i hi => hg i ω hi n hs)

end Bands
end TetrominoDeposition.Sh.AnchorCylinder
