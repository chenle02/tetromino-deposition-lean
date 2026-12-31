/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Retain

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

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b b₀ A c : ℝ}

lemma Small.raise_error {m : Counts} {d : Data} {o : Cut} {L e e' : ℝ}
    (h : Small S ρ L e d m o) (hs : S.Physical g) (he : e ≤ e') :
    Small S ρ L e' d m o := by
  refine ⟨h.1,fun j hj => ?_⟩
  have hr := Variables.radius_pos j
  have hb := mul_le_mul_of_nonneg_right he (hs.pos _ hr).le
  have hw := mul_le_mul_of_nonneg_right he (hs.W_pos hr).le
  obtain ⟨hl,ht⟩ := h.2 j hj
  refine ⟨hl.trans hb,fun opt ho J p i q v hu => ?_⟩
  obtain ⟨hv,hx⟩ := ht opt ho J p i q v hu
  refine ⟨hv.trans (add_le_add le_rfl hb),fun hv' => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hx hv'
  exact ⟨h₁.trans hw,h₂.trans hw,h₃.trans hw⟩

lemma thin (hs : S.Physical g) (hl : AnchorVacancyLaws.{u})
    (hm : MassBound.{u} S 4 (1/4) b) (hp : Positive.{u} S ρ ζ b₀)
    (ha : 0 < A) (hc : 0 < c) :
    ∃ C κ n₀ : ℝ, 0 < C ∧ 0 < κ ∧ 1 ≤ n₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
        ∀ F : Set Ω, MeasurableSet F → P.real Fᶜ ≤ A*d.n^(-c) →
          ∃ E, Retain S ρ b₀ P N d C κ E ∧ E ⊆ F := by
  obtain ⟨B,j,k,hB,hj,hk,h⟩ := hp.1
  obtain ⟨K,l,hK,_,h₂⟩ := hm.1 2 (c/4) (by norm_num) (by positivity)
  let κ := min j (c/4)
  let L := max A (K * A^(1/2 : ℝ))
  have hA : A ≤ L := le_max_left _ _
  have hL := ha.trans_le hA
  have hj' : κ ≤ j := min_le_left _ _
  have hc' : κ ≤ c/4 := min_le_right _ _
  refine ⟨B+L,κ,max k l,by positivity,by unfold κ; positivity,hk.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd F hF hprob
  obtain ⟨hk',hl'⟩ := max_le_iff.mp hn
  obtain ⟨G,hG,hG',hcut,hgood⟩ := h Ω P N hN d hk' hd
  have hn₁ := hk.trans hk'
  have hn₀ := zero_lt_one.trans_le hn₁
  have hB' := relax hn₁ hB.le le_rfl hj'
  refine ⟨G ∩ F,⟨hG.inter hF,?_,?_,?_⟩,inter_subset_right⟩
  · rw [compl_inter,add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (hG'.trans hB')
      (hprob.trans (relax hn₁ ha.le hA (by linarith))))
  · have hcost := (law hl hN hd.1).clock hF.compl (h₂ Ω P N hN d hl' hd.1).2
    have hsub : Discard ρ N d (G ∩ F) ⊆ Discard ρ N d G ∪ (univ ×ˢ Fᶜ) := by
      intro x hx
      by_cases hf : x.2 ∈ F
      · exact .inl (hx.imp_right fun h' => h'.imp_left fun h'' hg => h'' ⟨hg,hf⟩)
      · exact .inr ⟨mem_univ _,hf⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hcut hcost).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
    refine ENNReal.ofReal_le_ofReal (add_le_add hB' ?_)
    calc _ ≤ K * d.n^(c/4) * (A*d.n^(-c))^(1/2 : ℝ) := by gcongr
         _ ≤ _ := by
           rw [clock_cost hn₀ ha, show c/4-c/2 = -(c/4) by ring]
           exact relax hn₁ (by positivity) (le_max_right _ _) hc'
  · intro ω hω
    have hg := hgood ω hω.1
    refine ⟨hg.1,fun o ho hcon => (hg.2 o ho hcon).raise_error hs ?_⟩
    exact relax hn₁ hB.le (by linarith) hj'

end TetrominoDeposition.Sh.Refill
