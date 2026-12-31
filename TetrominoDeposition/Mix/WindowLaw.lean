/-
Le Chen. WindowPay from the six shared statements: the law of the box word for fixed outside
words, and the sum over all boxes and outside words.
-/
module

public import TetrominoDeposition.Mix.WindowSum

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- The words after and before the window, the box and the outer letters. -/
abbrev Outside := List Launch × List Launch × ℤ × ℕ × List Launch

lemma tsum_small {ι : Type*} {f : ι → ℝ} {β B : ℝ} (hβ : 0 ≤ β) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ s : Finset ι, β*∑ i ∈ s, f i ≤ B) : β*∑' i, f i ≤ B := by
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_le (fun i => mul_nonneg hβ (hf i)) fun s => ?_
  rw [← Finset.mul_sum]
  exact h s

/-- **window_pay.** `WindowPay` from the shared statements. -/
theorem window_pay (hs : StartCut) (hu : FirstUnique) (hm : MixSwap) (hx : CrossSwap)
    (hc : CoreSwap) (hB : BoxAtom.{v}) : WindowPay.{v} := by
  classical
  obtain ⟨C,hC,pay⟩ := box_pay hs hu hm hx hc
  refine ⟨C,hC,?_⟩
  intro α Ω _ P _ N B mk d H _ s t T hst htT l w a Λ r Y g hl ha ha' hΛ hg₀ hg c₁ c₂ c₃ c₄ c₅
    y u b hy hu' X
  have hl₀ : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hlog : 0 ≤ Real.log (8*l) := Real.log_nonneg (by linarith)
  have hY : 0 ≤ a*Y := (mul_nonneg hC.le hlog).trans c₄
  have hβ : 0 ≤ (α:ℝ)*(a*Y) := mul_nonneg α.2.1 hY
  have hγ : 0 ≤ C*(l:ℝ)^3 := by positivity
  have meas (f : List Launch → List Launch → List Launch → Prop) :
      MeasurableSet {ω | f (X t T ω) (X s t ω) (X 0 s ω)} := read_three mk d H hst htT f
  let E : (z : Outside) → Set (Shape (ZMod (z.2.2.2.1+1))) := fun z =>
    {σ | ∃ V, outerPart z.2.2.1 z.2.2.2.1 V = z.2.2.2.2 ∧
      shape (boxPart z.2.2.1 z.2.2.2.1 V) = σ ∧
      OldBox d H l Λ r Y y u b g z.1 V z.2.1 z.2.2.1 z.2.2.2.1}
  let F : Outside → Set Ω := fun z => {ω | X t T ω = z.1 ∧ X 0 s ω = z.2.1 ∧
    outerPart z.2.2.1 z.2.2.2.1 (X s t ω) = z.2.2.2.2}
  let Old : Outside → Set Ω := fun z =>
    {ω | ω ∈ F z ∧ shape (boxPart z.2.2.1 z.2.2.2.1 (X s t ω)) ∈ E z}
  let New : Outside → Set Ω := fun z =>
    {ω | ω ∈ F z ∧ NewBox l y u b g (X t T ω) (X s t ω) (X 0 s ω) z.2.2.1 z.2.2.2.1}
  have hF (z : Outside) : MeasurableSet (F z) :=
    meas fun U V R => U = z.1 ∧ R = z.2.1 ∧ outerPart z.2.2.1 z.2.2.2.1 V = z.2.2.2.2
  have hNew (z : Outside) : MeasurableSet (New z) :=
    meas fun U V R => (U = z.1 ∧ R = z.2.1 ∧ outerPart z.2.2.1 z.2.2.2.1 V = z.2.2.2.2) ∧
      NewBox l y u b g U V R z.2.2.1 z.2.2.2.1
  -- one box and one outside word
  have one (z : Outside) : (α:ℝ)*(a*Y)*P.real (Old z) ≤ C*(l:ℝ)^3*P.real (New z) := by
    obtain ⟨U,R,m,K,O⟩ := z
    by_cases hr : d ≤ m+1 ∧ m+K+1 < d+H
    swap
    · have : Old (U,R,m,K,O) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro ω ⟨-,V,-,-,-,A,i,-,-,h₁,h₂,-⟩
        exact hr ⟨h₁,h₂⟩
      rw [this,measureReal_empty,mul_zero]
      exact mul_nonneg hγ measureReal_nonneg
    obtain ⟨c,hc₀,law⟩ := hB α Ω P N B mk d H s t T hst htT m K hr.1 hr.2 U R O
    let G : Ω → List (Label (K+1)) := fun ω => boxPart m K (X s t ω)
    have hG (W : List (Label (K+1))) : MeasurableSet {ω | G ω = W} :=
      meas fun _ V _ => boxPart m K V = W
    have law' (W : List (Label (K+1))) :
        P.real {ω | ω ∈ F (U,R,m,K,O) ∧ G ω = W} = c*wordMass α (t-s) W := by
      rw [← law W]
      congr 1
      ext ω
      exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩
    have hsh := shape_law (hF (U,R,m,K,O)) hG law' (E (U,R,m,K,O))
    have hσ (σ : Shape (ZMod (K+1))) : 0 ≤ shapeMass α (t-s) σ := by
      have h₁ := α.2.1
      have h₂ : 0 ≤ 1-(α:ℝ) := by linarith [α.2.2]
      unfold shapeMass flatMass
      positivity
    change (α:ℝ)*(a*Y)*P.real {ω | ω ∈ F (U,R,m,K,O) ∧ shape (G ω) ∈ E (U,R,m,K,O)} ≤ _
    rw [hsh,← mul_assoc]
    refine tsum_small (mul_nonneg hβ hc₀)
      (fun σ => Set.indicator_nonneg (fun σ _ => hσ σ) σ) fun Q => ?_
    rw [Finset.sum_indicator_eq_sum_filter]
    obtain ⟨S,h₁,h₂⟩ := pay α (t-s) d H l w a Λ r Y g hl ha ha' hΛ hg c₁ c₂ c₃ c₄ c₅ y u b hy hu'
      U R O m K (Q.filter fun σ => σ ∈ E (U,R,m,K,O)) fun σ hσ => (Finset.mem_filter.1 hσ).2
    have h₃ : c*∑ W ∈ S, wordMass α (t-s) W ≤ P.real (New (U,R,m,K,O)) := by
      rw [Finset.mul_sum,← Finset.sum_congr rfl fun W _ => law' W,
        ← measureReal_biUnion_finset]
      · refine measureReal_mono (Set.iUnion₂_subset fun W hW ω hω => ⟨hω.1,?_⟩)
        obtain ⟨⟨e₁,e₂,e₃⟩,e₄⟩ := hω
        have := h₁ W hW (X s t ω) e₃ e₄
        change NewBox l y u b g (X t T ω) (X s t ω) (X 0 s ω) m K
        rw [e₁,e₂]
        exact this
      · intro W _ W' _ hW
        exact Set.disjoint_left.2 fun ω h₁ h₂ => hW (h₁.2.symm.trans h₂.2)
      · exact fun W _ => (hF _).inter (hG W)
    calc (α:ℝ)*(a*Y)*c*∑ σ ∈ Q.filter (fun σ => σ ∈ E (U,R,m,K,O)), shapeMass α (t-s) σ
        = c*((α:ℝ)*(a*Y)*∑ σ ∈ Q.filter (fun σ => σ ∈ E (U,R,m,K,O)), shapeMass α (t-s) σ) := by
          ring
      _ ≤ c*(C*(l:ℝ)^3*∑ W ∈ S, wordMass α (t-s) W) := mul_le_mul_of_nonneg_left h₂ hc₀
      _ = C*(l:ℝ)^3*(c*∑ W ∈ S, wordMass α (t-s) W) := by ring
      _ ≤ C*(l:ℝ)^3*P.real (New (U,R,m,K,O)) := mul_le_mul_of_nonneg_left h₃ hγ
  -- the old event is covered, the new events are disjoint
  have cover : {ω | OldIn d H l Λ r Y y u b g (X t T ω) (X s t ω) (X 0 s ω)} ⊆ ⋃ z, Old z := by
    rintro ω ⟨h₁,A,i,m,K,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    exact Set.mem_iUnion.2 ⟨(X t T ω,X 0 s ω,m,K,outerPart m K (X s t ω)),⟨rfl,rfl,rfl⟩,
      X s t ω,rfl,rfl,h₁,A,i,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  have disj : Pairwise fun z z' => Disjoint (New z) (New z') := by
    rintro ⟨U,R,m,K,O⟩ ⟨U',R',m',K',O'⟩ hz
    refine Set.disjoint_left.2 ?_
    rintro ω ⟨⟨e₁,e₂,e₃⟩,n₁⟩ ⟨⟨e₁',e₂',e₃'⟩,n₂⟩
    obtain ⟨h₁,h₂⟩ := newBox_unique hu hy n₁ n₂
    simp only at e₁ e₂ e₃ e₁' e₂' e₃' h₁ h₂
    subst h₁ h₂
    exact hz (by rw [← e₁,← e₂,← e₃,← e₁',← e₂',← e₃'])
  have sub : ⋃ z, New z ⊆ {ω | NewIn y u b g (X t T ω) (X s t ω) (X 0 s ω)} := by
    refine Set.iUnion_subset ?_
    rintro z ω ⟨-,h₁,A,i,h₂,-⟩
    exact ⟨⟨A,i,h₂⟩,h₁⟩
  have conv (β : ℝ) (hβ : 0 ≤ β) (S : Set Ω) :
      ENNReal.ofReal (β*P.real S) = ENNReal.ofReal β*P S := by
    rw [ENNReal.ofReal_mul hβ,ofReal_measureReal]
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ measureReal_nonneg)).1 ?_
  rw [conv _ hβ,conv _ hγ]
  calc _ ≤ ENNReal.ofReal ((α:ℝ)*(a*Y))*∑' z, P (Old z) := by
        gcongr
        exact (measure_mono cover).trans (measure_iUnion_le _)
    _ = ∑' z, ENNReal.ofReal ((α:ℝ)*(a*Y))*P (Old z) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' z, ENNReal.ofReal (C*(l:ℝ)^3)*P (New z) := by
        refine tsum_le_tsum fun z => ?_
        rw [← conv _ hβ,← conv _ hγ]
        exact ENNReal.ofReal_le_ofReal (one z)
    _ = ENNReal.ofReal (C*(l:ℝ)^3)*P (⋃ z, New z) := by
        rw [ENNReal.tsum_mul_left,measure_iUnion disj hNew]
    _ ≤ _ := by
        gcongr

end TetrominoDeposition.Mix
