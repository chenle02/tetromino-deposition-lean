/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Positions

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

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Data} {S : Scales} {C b c : ℝ}

def OnEvent (c C b : ℝ) (S : Scales) (d : Data) (n : Counts) :=
  good n ∧ d.WitnessEvent n C b ∧
  Close d n (S.B ((d.T : ℝ)^(3/4 : ℝ))) ((d.T : ℝ)^(-c) * S.W d.T)

lemma event (hc : 0 < c) (hd : Diameter.{u} S c) (hw : WitnessBound.{u} S 4 (1/4) C b) :
    Uniform.{u} S 4 (1/4) fun A Ω _ P N d =>
      (∀ L ∈ ({d.A,d.right} : Set Sources), ∀ i, |(L.site i : ℝ)| ≤ (d.T : ℝ)^2) →
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ A * d.n^(-c) ∧
        ∀ ω ∈ E, OnEvent c C b S d (N ω) := by
  obtain ⟨K,T,hK,ht,hd⟩ := hd
  obtain ⟨B,n,hB,_,hw⟩ := hw c hc
  refine ⟨B+(K+K),max n T,by positivity,ht.trans (le_max_right _ _),?_⟩
  intro Ω _ P _ N hN d hn ha hs
  obtain ⟨F,hf,hf',hw⟩ := hw Ω P N hN d ((le_max_left _ _).trans hn) ha
  have hd' := hd Ω P N hN d (((le_max_right _ _).trans hn).trans ha.2.1)
  have h1 : d.A ∈ ({d.A,d.right} : Set Sources) := by simp
  have h2 : d.right ∈ ({d.A,d.right} : Set Sources) := by simp
  obtain ⟨G,hg,hg',hg''⟩ := hd' _ h1 (hs _ h1)
  obtain ⟨H,hh,hh',hh''⟩ := hd' _ h2 (hs _ h2)
  refine ⟨F ∩ (G ∩ H),hf.inter (hg.inter hh),?_,?_⟩
  · have hle : K * (d.T : ℝ)^(-c) ≤ K * d.n^(-c) := by
      have hn' := zero_lt_one.trans_le ha.1
      rw [Real.rpow_neg (hn'.le.trans ha.2.1),Real.rpow_neg hn'.le]
      have ht' := hn'.trans_le ha.2.1
      gcongr
      exact ha.2.1
    rw [compl_inter,compl_inter,add_mul,add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hf' ((measureReal_union_le _ _).trans
      (add_le_add (hg'.trans hle) (hh'.trans hle))))
  · rintro ω ⟨ho,hg₁,hh₁⟩
    refine ⟨(hw ω ho).1,(hw ω ho).2,?_⟩
    intro L hL
    rcases Set.mem_insert_iff.mp hL with rfl|hL
    · exact hg'' ω hg₁
    · obtain rfl := Set.mem_singleton_iff.mp hL
      exact hh'' ω hh₁

end TetrominoDeposition.Sh.Refill
