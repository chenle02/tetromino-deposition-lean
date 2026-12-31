/-
Le Chen. WindowPay from the shared statements. For fixed words outside the box and a fixed box
the old shapes are summed by BoxSum. The first crossing determines the box and the outside
words, so the sum over them costs nothing.
-/
module

public import TetrominoDeposition.Mix.WindowNew
public import TetrominoDeposition.Mix.BoxSumJoin
public import TetrominoDeposition.Mix.LettersClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

variable {y i i' c m m' n n' : ℤ} {u b g : ℝ} {K K' l : ℕ} {U V R A A' : List Launch}

/-- The old event with the box (m,m+K]. -/
def OldBox (d : ℤ) (H l : ℕ) (Λ r Y : ℝ) (y : ℤ) (u b g : ℝ) (U V R : List Launch) (m : ℤ)
    (K : ℕ) : Prop :=
  suffixHeight u (U ++ V ++ R) y - u*y + b - suffixHeight u (U ++ V ++ R) 0 ≤ g ∧
  ∃ A i, CrossesIn y u b U V R A i ∧ BoxAt V l (crossSite y u b (U ++ A) i) m (m+K) ∧
    d ≤ m+1 ∧ m+K+1 < d+H ∧ K+1 ≤ 4*l ∧
    RegularShape Λ r (shape (boxPart m K V)) ∧ Y ≤ allLayers r (shape (boxPart m K V))

/-- The new event with the box (m,m+K]. -/
def NewBox (l : ℕ) (y : ℤ) (u b g : ℝ) (U V R : List Launch) (m : ℤ) (K : ℕ) : Prop :=
  netGain y u b g (U ++ V ++ R) ∧
  ∃ A i, CrossesIn y u b U V R A i ∧ BoxAt V l (crossSite y u b (U ++ A) i) m (m+K)

lemma crosses_unique (hu : FirstUnique) (hy : 1 ≤ y) (h : CrossesIn y u b U V R A i)
    (h' : CrossesIn y u b U V R A' i') : A = A' ∧ i = i' := by
  obtain ⟨D,rfl,f⟩ := h
  obtain ⟨D',e,f'⟩ := h'
  have : (U ++ A) ++ (some i,true) :: (D ++ R) = (U ++ A') ++ (some i',true) :: (D' ++ R) := by
    have := congrArg (fun X => U ++ X ++ R) e
    simpa using this
  obtain ⟨h₁,h₂,-⟩ := hu y u b _ _ _ _ _ _ hy this f f'
  exact ⟨List.append_cancel_left h₁,h₂⟩

lemma box_unique (h : BoxAt V l c m n) (h' : BoxAt V l c m' n') : m = m' ∧ n = n' := by
  obtain ⟨⟨a₁,a₂,a₃⟩,b₁,b₂,b₃⟩ := h
  obtain ⟨⟨a₁',a₂',a₃'⟩,b₁',b₂',b₃'⟩ := h'
  constructor
  · rcases lt_trichotomy m m' with h|h|h
    · exact absurd a₂' (a₃ m' h a₁')
    · exact h
    · exact absurd a₂ (a₃' m h a₁)
  · rcases lt_trichotomy n n' with h|h|h
    · exact absurd b₂ (b₃' n b₁ h)
    · exact h
    · exact absurd b₂' (b₃ n' b₁' h)

lemma newBox_unique (hu : FirstUnique) (hy : 1 ≤ y) (h : NewBox l y u b g U V R m K)
    (h' : NewBox l y u b g U V R m' K') : m = m' ∧ K = K' := by
  obtain ⟨-,A,i,x,q⟩ := h
  obtain ⟨-,A',i',x',q'⟩ := h'
  obtain ⟨rfl,rfl⟩ := crosses_unique hu hy x x'
  obtain ⟨e₁,e₂⟩ := box_unique q q'
  exact ⟨e₁,by omega⟩

/-- An old window with a box has a mark. -/
lemma mark_exists (hs : StartCut) (hy : 1 ≤ y) (hl : 2 ≤ l) (hx : CrossesIn y u b U V R A i)
    (hb : BoxAt V l (crossSite y u b (U ++ A) i) m (m+K)) :
    ∃ μ : Mark (ZMod (K+1)), Marked m K V A i (crossSite y u b (U ++ A) i) μ ∧
      μ.whole = shape (boxPart m K V) := by
  obtain ⟨D,hV,hf⟩ := hx
  obtain ⟨-,-,hi⟩ := cross_inside hs hy hl (V:=V) (by rw [hV]; simp) hf hb
  obtain ⟨⟨a,e⟩,ha⟩ := Option.isSome_iff_exists.1 hi
  obtain rfl : e = true := congrArg Prod.snd (decode_code ha)
  have hc : crossSite y u b (U ++ A) i ∈ Set.Ioc m (m+K) := by
    have h₁ := hb.1.1
    have h₂ := hb.2.1
    rw [Set.mem_Ioc]
    omega
  obtain ⟨z,hz,hcz⟩ := site_label hc
  refine ⟨⟨(shape (boxPart m K A)).1,(shape (boxPart m K A)).2,a,(shape (boxPart m K D)).1,
    (shape (boxPart m K D)).2,z⟩,⟨D,hV,rfl,rfl,ha,hz,hcz⟩,?_⟩
  rw [hV,boxPart_append,boxPart_cons ha,shape_append]
  rfl

/-- **box_pay.** For fixed words U and R, outer letters O and a box: finitely many old shapes have
at most the mass of finitely many new box words, up to the factor of `WindowPay`. -/
theorem box_pay (hs : StartCut) (hu : FirstUnique) (hm : MixSwap) (hx : CrossSwap)
    (hc : CoreSwap) : ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval) (h : Time) (d : ℤ) (H l w : ℕ)
      (a Λ r Y g : ℝ), 2 ≤ l → 0 < a → a ≤ 1/8 → 1 ≤ Λ → 2*g ≤ w →
      a*Λ*(4*l)^2 ≤ 1 → a*Λ*(4*l)*r ≤ 1 → C*Real.log (8*l) ≤ r →
      C*Real.log (8*l) ≤ a*Y → C*w^2*Real.log (8*l) ≤ a*Y →
      ∀ (y : ℤ) (u b : ℝ), 1 ≤ y → 0 ≤ u → ∀ (U R O : List Launch) (m : ℤ) (K : ℕ),
      ∀ E : Finset (Shape (ZMod (K+1))), (∀ σ ∈ E, ∃ V, outerPart m K V = O ∧
          shape (boxPart m K V) = σ ∧ OldBox d H l Λ r Y y u b g U V R m K) →
        ∃ S : Finset (List (Label (K+1))), (∀ W ∈ S, ∀ V, outerPart m K V = O →
            boxPart m K V = W → NewBox l y u b g U V R m K) ∧
          (α:ℝ)*(a*Y)*∑ σ ∈ E, shapeMass α h σ ≤ C*(l:ℝ)^3*∑ W ∈ S, wordMass α h W := by
  classical
  obtain ⟨C₁,hC₁,hsum⟩ := box_sum
  refine ⟨64*C₁,by positivity,?_⟩
  intro α h d H l w a Λ r Y g hl ha ha' hΛ hg c₁ c₂ c₃ c₄ c₅ y u b hy hu' U R O m K E hE
  rcases E.eq_empty_or_nonempty with rfl|⟨σ₀,hσ₀⟩
  · exact ⟨∅,by simp,by simp⟩
  have hK : K+1 ≤ 4*l := by
    obtain ⟨V,-,-,-,A,i,-,-,-,-,hK,-⟩ := hE σ₀ hσ₀
    exact hK
  -- one marked window for each shape
  have hE' : ∀ σ ∈ E, ∃ (μ : Mark (ZMod (K+1))) (V A : List Launch) (i : ℤ),
      outerPart m K V = O ∧ shape (boxPart m K V) = σ ∧ μ.whole = σ ∧
      suffixHeight u (U ++ V ++ R) y - u*y + b - suffixHeight u (U ++ V ++ R) 0 ≤ g ∧
      CrossesIn y u b U V R A i ∧ BoxAt V l (crossSite y u b (U ++ A) i) m (m+K) ∧
      RegularShape Λ r σ ∧ Y ≤ allLayers r σ ∧
      Marked m K V A i (crossSite y u b (U ++ A) i) μ := by
    intro σ hσ
    obtain ⟨V,h₁,rfl,h₂,A,i,h₃,h₄,-,-,-,h₅,h₆⟩ := hE σ hσ
    obtain ⟨μ,h₇,h₈⟩ := mark_exists hs hy hl h₃ h₄
    exact ⟨μ,V,A,i,h₁,rfl,h₈,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have : Nonempty (Mark (ZMod (K+1))) := ⟨⟨0,[],0,0,[],0⟩⟩
  choose! μ V A i k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ using hE'
  let o : ZMod (K+1) := ((K:ℕ) : ZMod (K+1))
  let J := E.image μ
  have fin := made_finite J o w
  let S := fin.toFinset
  have hnew : ∀ σ ∈ E, ∀ n₀ W, (μ σ).makes o w n₀ W → ∀ V', outerPart m K V' = O →
      boxPart m K V' = W → netGain y u b g (U ++ V' ++ R) ∧ ∃ A' i', CrossesIn y u b U V' R A' i' ∧
        BoxAt V' l (crossSite y u b (U ++ A') i') m (m+K) ∧ (boxPart m K A').length = n₀ := by
    intro σ hσ n₀ W mk V' hO hW
    obtain ⟨p₁,p₂,A',p₃,p₄,p₅⟩ := new_in hm hx hc hy hu' hl (k₅ σ hσ) (k₆ σ hσ) (k₄ σ hσ) hg (μ σ)
      (k₉ σ hσ) (V':=V') (by rw [hW]; exact mk) (hO.trans (k₁ σ hσ).symm)
    exact ⟨p₁,A',i σ,p₃,by rw [p₄]; exact p₂,p₅⟩
  let win : List (Label (K+1)) → List Launch := fun W => boxLaunches m K W ++ O
  have hO₀ : outerPart m K O = O ∧ boxPart m K O = [] := by
    rw [← k₁ σ₀ hσ₀]
    exact ⟨outer_outer _,boxPart_outer _⟩
  have win₁ (W : List (Label (K+1))) : outerPart m K (win W) = O := by
    rw [outer_append,outside_launches,hO₀.1]
    rfl
  have win₂ (W : List (Label (K+1))) : boxPart m K (win W) = W := by
    rw [boxPart_append,boxPart_launches,hO₀.2,List.append_nil]
  let place : List (Label (K+1)) → ℕ := fun W =>
    if h : ∃ A i, CrossesIn y u b U (win W) R A i then (boxPart m K h.choose).length else 0
  refine ⟨S,fun W hW V' hO hV' => ?_,?_⟩
  · obtain ⟨ν,hν,n₀,mk⟩ := fin.mem_toFinset.1 hW
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 hν
    obtain ⟨p₁,A',i',p₂,p₃,-⟩ := hnew σ hσ n₀ W mk V' hO hV'
    exact ⟨p₁,A',i',p₂,p₃⟩
  have hl₀ : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hK' : ((K+1:ℕ):ℝ) ≤ 4*l := by exact_mod_cast hK
  have hK₀ : (1:ℝ) ≤ ((K+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos K
  have hlog₀ : 0 ≤ Real.log (2*((K+1:ℕ):ℝ)) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2*((K+1:ℕ):ℝ)) ≤ Real.log (8*l) :=
    Real.log_le_log (by linarith) (by linarith)
  have hC : C₁*Real.log (2*((K+1:ℕ):ℝ)) ≤ 64*C₁*Real.log (8*l) := by
    have : C₁*Real.log (2*((K+1:ℕ):ℝ)) ≤ C₁*Real.log (8*l) := by gcongr
    have : 0 ≤ C₁*Real.log (8*l) := mul_nonneg hC₁.le (hlog₀.trans hlog)
    linarith
  have hr : 0 ≤ r := (mul_nonneg (by positivity) (hlog₀.trans hlog)).trans c₃
  have key := hsum (K+1) α h o a r Y Λ w J S place ha ha' hΛ
    (le_trans (by gcongr) c₁) (le_trans (by gcongr) c₂) (hC.trans c₃) (hC.trans c₄)
    (le_trans (by
      have := mul_le_mul_of_nonneg_left hC (sq_nonneg (w:ℝ))
      linarith) c₅)
    (by
      rintro ν hν ν' hν' e
      obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hν)
      obtain ⟨σ',hσ',rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hν')
      rw [k₃ σ hσ,k₃ σ' hσ'] at e
      rw [e])
    (by
      intro ν hν
      obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 hν
      refine ⟨fun e => ?_,by rw [k₃ σ hσ]; exact k₇ σ hσ,by rw [k₃ σ hσ]; exact k₈ σ hσ⟩
      obtain ⟨D,-,-,-,-,hz,-⟩ := k₉ σ hσ
      rw [e,ZMod.val_natCast_of_lt (Nat.lt_succ_self K)] at hz
      exact lt_irrefl _ hz)
    (by
      intro ν hν n₀ W mk
      refine ⟨fin.mem_toFinset.2 ⟨ν,hν,n₀,mk⟩,?_⟩
      obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.1 hν
      obtain ⟨-,A',i',p₂,-,p₄⟩ := hnew σ hσ n₀ W mk (win W) (win₁ W) (win₂ W)
      have ex : ∃ A i, CrossesIn y u b U (win W) R A i := ⟨A',i',p₂⟩
      obtain ⟨i'',hi''⟩ := ex.choose_spec
      have : ex.choose = A' := (crosses_unique hu hy hi'' p₂).1
      simp only [place,ex,dite_true]
      rw [this,p₄])
  rw [Finset.sum_image fun σ hσ σ' hσ' e => by
    rw [← k₃ σ hσ,← k₃ σ' hσ',e]] at key
  rw [Finset.sum_congr rfl fun σ hσ => by rw [k₃ σ hσ]] at key
  refine key.trans ?_
  have hw : 0 ≤ ∑ W ∈ S, wordMass α h W := Finset.sum_nonneg fun W _ => word_nonneg h W
  have h₃ : ((K+1:ℕ):ℝ)^3 ≤ (4*(l:ℝ))^3 := by gcongr
  calc C₁*((K+1:ℕ):ℝ)^3*∑ W ∈ S, wordMass α h W ≤ C₁*(4*(l:ℝ))^3*∑ W ∈ S, wordMass α h W := by
        gcongr
    _ = 64*C₁*(l:ℝ)^3*∑ W ∈ S, wordMass α h W := by ring

end TetrominoDeposition.Mix
