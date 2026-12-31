/-
Le Chen. The good event fails with probability at most 1/8: a sum over the windows, the blocks
and the boxes. The constants do not depend on the fraction of sticky launches. With a good
word the regular word has many complete layers.
-/
module

public import TetrominoDeposition.Mix.BadShare
public import TetrominoDeposition.Mix.SmallSums

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- A finite union of events with a common bound. -/
lemma union_card {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Finset ι) (f : ι → Set Ω)
    {b : ℝ} (h : ∀ i ∈ S, P.real (f i) ≤ b) : P.real (⋃ i ∈ S, f i) ≤ S.card*b := by
  refine (measureReal_biUnion_finset_le S f).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

/-- **good_prob.** -/
theorem good_prob : GoodProb.{v} := by
  classical
  obtain ⟨cq,Cq,hcq,hCq,hQ⟩ := quietEnds.{v}
  obtain ⟨cm,hcm,hM⟩ := manyLetters.{v}
  obtain ⟨Λ,Cr,hΛ,hCr,hR⟩ := regularWindow
  let c := min cq (min cm 1)
  have hc : 0 < c := lt_min hcq (lt_min hcm one_pos)
  have hc₁ : c ≤ cq := min_le_left _ _
  have hc₂ : c ≤ cm := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃ : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁,hC₁,h₁⟩ := small_poly (A:=3*(Cq+4*Cr+2)) (by positivity) hc
  obtain ⟨C₂,hC₂,h₂⟩ := small_power (A:=192*Cr) (by positivity) hΛ
  refine ⟨Λ,max C₁ C₂,hΛ,hC₁.trans (le_max_left _ _),?_⟩
  intro α Ω _ P _ N B g h l M r hM₁ hα hα' hl hr
  have hM₀ : (1:ℝ) ≤ M := by exact_mod_cast hM₁
  have hN : (3:ℝ) ≤ 2+M := by linarith
  have hlogN := log_three hN
  have hl' : C₁*Real.log (2+M) ≤ l :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hl
  have hl₀ : (0:ℝ) < l := lt_of_lt_of_le (by positivity) hl'
  have hl₁ : 1 ≤ l := Nat.cast_pos.1 hl₀
  have hl₂ : (1:ℝ) ≤ l := by exact_mod_cast hl₁
  have hx : 3 ≤ (2+(M:ℝ))*l := by nlinarith
  obtain ⟨hr₁,h₂⟩ := h₂ _ r hx
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [log_three hx])).trans hr)
  have h₁ := h₁ _ _ hN hl₀.le hl'
  have hh : 1/2 ≤ (h:ℝ) := by
    have := mul_le_mul_of_nonneg_right α.2.2 (NNReal.coe_nonneg h)
    linarith
  set R : ℕ := (M+2)*l with hRd
  set e₁ := Real.exp (-(c*l)) with he₁
  set e₂ := Real.exp (-(r/Λ)) with he₂
  have e₁p : 0 < e₁ := Real.exp_pos _
  have e₂p : 0 < e₂ := Real.exp_pos _
  let s : ℕ → Time := fun j => j*h
  have hst (j : ℕ) : s j ≤ s j+h := le_self_add
  have hsub (j : ℕ) : s j+h-s j = h := add_tsub_cancel_left _ _
  have hdiff (j : ℕ) : ((s j+h : Time):ℝ)-s j = h := by push_cast; ring
  -- the three kinds of bad events
  let Q : ℕ → ℤ → Set Ω := fun j d => {ω | ∀ m : ℤ, d ≤ m → m < d+l →
    ¬ Quiet m (windowLaunches (-(R+l:ℕ):ℤ) (2*(R+l)+2) (N ω) (B ω) (s j) (s j+h))}
  let X : ℕ → ℤ → ℕ → Set Ω := fun j m K => {ω | ∃ _ : NeZero K,
    ¬ (badShare α h Λ r K (windowWord (m+1) K (N ω) (B ω) (s j) (s j+h)) ≤ 1/2 ∧
      (K:ℝ)*h/2 ≤ (windowWord (m+1) K (N ω) (B ω) (s j) (s j+h)).length)}
  have bQ (j : ℕ) (d : ℤ) : P.real (Q j d) ≤ Cq*e₁ := by
    refine (hQ α Ω P N B g (-(R+l:ℕ):ℤ) (2*(R+l)+2) (s j) (s j+h) (hst j)
      (by rw [hdiff]; exact hα') d l).trans ?_
    rw [he₁]
    gcongr
  have bX (j : ℕ) (m : ℤ) (K : ℕ) (h₃ : 2*l ≤ K) (h₄ : K+2 ≤ 4*l) :
      P.real (X j m K) ≤ 2*(Cr*(16*(l:ℝ)^2*e₂+e₁))+e₁ := by
    have : NeZero K := ⟨by omega⟩
    have k₁ : 2*(l:ℝ) ≤ K := by exact_mod_cast h₃
    have k₂ : ((K+1:ℕ):ℝ) ≤ 4*l := by exact_mod_cast (by omega : K+1 ≤ 4*l)
    have hsb : X j m K ⊆
        {ω | 1/2 < badShare α (s j+h-s j) Λ r K (windowWord (m+1) K (N ω) (B ω) (s j) (s j+h))} ∪
        {ω | ((windowWord (m+1) K (N ω) (B ω) (s j) (s j+h)).length:ℝ) <
          K*(((s j+h : Time):ℝ)-s j)/2} := by
      rintro ω ⟨_,hω⟩
      rw [hsub,hdiff]
      rcases not_and_or.1 hω with h|h
      · exact Or.inl (not_le.1 h)
      · exact Or.inr (not_le.1 h)
    refine (measureReal_mono hsb (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · refine (share_tail g (hst j) (m+1) Λ r).trans ?_
      rw [hsub]
      have hreg := hR (K+1) α h (r/Λ) hα' hr₁
      rw [mul_div_cancel₀ r (by linarith : Λ ≠ 0)] at hreg
      have e₃ : Real.exp (-((K+1:ℕ):ℝ)) ≤ e₁ := by
        rw [he₁]
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith
      have e₄ : ((K+1:ℕ):ℝ)^2*e₂ ≤ 16*(l:ℝ)^2*e₂ := by
        have : ((K+1:ℕ):ℝ)^2 ≤ (4*l)^2 := by gcongr
        refine mul_le_mul_of_nonneg_right (this.trans_eq (by ring)) e₂p.le
      refine mul_le_mul_of_nonneg_left (hreg.trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (add_le_add e₄ e₃) hCr.le
    · refine (hM α Ω P N B g (m+1) K (s j) (s j+h) (hst j)).trans ?_
      rw [hdiff,he₁]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : (l:ℝ) ≤ K*h := by nlinarith
      exact mul_le_mul hc₂ this hl₀.le hcm.le
  have cover : (goodEvent α h Λ r l M N B)ᶜ ⊆ ⋃ j ∈ Finset.range M,
      ((⋃ d ∈ Finset.Icc (-(R:ℤ)) R, Q j d) ∪
        ⋃ m ∈ Finset.Icc (-(R:ℤ)) R, ⋃ K ∈ Finset.Icc (2*l) (4*l-2), X j m K) := by
    intro ω hω
    simp only [goodEvent,Set.mem_compl_iff,Set.mem_ofPred_eq,not_forall] at hω
    obtain ⟨j,hj,hω⟩ := hω
    refine Set.mem_iUnion₂.2 ⟨j,Finset.mem_range.2 hj,?_⟩
    rcases not_and_or.1 hω with hω|hω
    · left
      simp only [not_forall] at hω
      obtain ⟨d,hd,hω⟩ := hω
      refine Set.mem_iUnion₂.2 ⟨d,Finset.mem_Icc.2 (abs_le.1 hd),fun m m₁ m₂ m₃ => ?_⟩
      exact hω ⟨m,m₁,m₂,m₃⟩
    · right
      simp only [not_forall] at hω
      obtain ⟨m,K,hK,hm,k₁,k₂,hω⟩ := hω
      refine Set.mem_iUnion₂.2 ⟨m,Finset.mem_Icc.2 (abs_le.1 hm),?_⟩
      exact Set.mem_iUnion₂.2 ⟨K,Finset.mem_Icc.2 ⟨k₁,by omega⟩,hK,hω⟩
  have cR : ((Finset.Icc (-(R:ℤ)) R).card:ℝ) ≤ 3*((2+M)*l) := by
    rw [Int.card_Icc]
    have : ((R:ℤ)+1- -(R:ℤ)).toNat = 2*R+1 := by omega
    rw [this,hRd]
    push_cast
    linarith
  have cK : ((Finset.Icc (2*l) (4*l-2)).card:ℝ) ≤ 2*l := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : 4*l-2+1-2*l ≤ 2*l)
  set b := 2*(Cr*(16*(l:ℝ)^2*e₂+e₁))+e₁ with hb
  have hb₀ : 0 ≤ b := by positivity
  have total : P.real (goodEvent α h Λ r l M N B)ᶜ ≤
      M*(3*((2+M)*l)*(Cq*e₁)+3*((2+M)*l)*(2*l*b)) := by
    refine (measureReal_mono cover (measure_ne_top _ _)).trans ((union_card _ _ fun j _ => ?_).trans_eq
      (by rw [Finset.card_range]))
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (union_card _ _ fun d _ => bQ j d).trans ?_
      gcongr
    · refine (union_card _ _ fun m _ => (union_card _ _ fun K hK => ?_)).trans
        (mul_le_mul cR (mul_le_mul_of_nonneg_right cK hb₀) (by positivity) (by positivity))
      rw [Finset.mem_Icc] at hK
      exact bX j m K hK.1 (by omega)
  refine total.trans ?_
  have n₁ : (M:ℝ) ≤ 2+M := by linarith
  have l₁ : (l:ℝ) ≤ (l:ℝ)^3 := le_self_pow₀ hl₂ (by norm_num)
  have l₂ : (l:ℝ)^2 ≤ (l:ℝ)^3 := pow_le_pow_right₀ hl₂ (by norm_num)
  calc (M:ℝ)*(3*((2+M)*l)*(Cq*e₁)+3*((2+M)*l)*(2*l*b))
      ≤ (2+M)*(3*((2+M)*l)*(Cq*e₁)+3*((2+M)*l)*(2*l*b)) := by gcongr
    _ = 3*Cq*(2+M)^2*e₁*(l:ℝ)+3*(4*Cr+2)*(2+M)^2*e₁*(l:ℝ)^2+192*Cr*((2+M)^2*(l:ℝ)^4)*e₂ := by
        rw [hb]
        ring
    _ ≤ 3*Cq*(2+M)^2*e₁*(l:ℝ)^3+3*(4*Cr+2)*(2+M)^2*e₁*(l:ℝ)^3+
          192*Cr*((2+M)^4*(l:ℝ)^4)*e₂ := by
        have : (2+(M:ℝ))^2 ≤ (2+M)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr
    _ = 3*(Cq+4*Cr+2)*(2+M)^2*(l:ℝ)^3*e₁+192*Cr*((2+M)*l)^4*e₂ := by ring
    _ ≤ 1/16+1/16 := add_le_add h₁ h₂
    _ = 1/8 := by norm_num

/-- The vacancy letters only add to the length. -/
lemma drop_length (K : ℕ) (X : List (Label (K+1))) : (dropVacancy K X).length ≤ X.length :=
  List.length_filterMap_le _ _

/-- **old_layers.** A regular word whose ordinary part has at least K h/2 letters has at least
1/(12α) complete layers. -/
theorem old_layers {α h Λ r : ℝ} {l K : ℕ} (hα : 0 < α) (hh : 1/2 ≤ α*h) (hΛ : 1 ≤ Λ) (hr : 1 ≤ r)
    (hl : 2 ≤ l) (h₁ : 2*l ≤ K) (h₂ : K+2 ≤ 4*l) (hs : 156*Λ*(α*l*r) ≤ 1)
    (X : List (Label (K+1))) (hX : RegularShape Λ r (shape X))
    (hK : (K:ℝ)*h/2 ≤ (dropVacancy K X).length) : 1/(12*α) ≤ allLayers r (shape X) := by
  have key := word_layers (by linarith) X hX
  rw [ZMod.card] at key
  refine le_trans ?_ key
  have l₀ : (2:ℝ) ≤ l := by exact_mod_cast hl
  have k₁ : 2*(l:ℝ) ≤ K := by exact_mod_cast h₁
  have k₂ : ((K+1:ℕ):ℝ) ≤ 4*l := by exact_mod_cast (by omega : K+1 ≤ 4*l)
  have k₃ : ((K+1:ℕ):ℝ) = K+1 := by push_cast; ring
  have hh' : 1/(2*α) ≤ h := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hh₀ : 0 < h := lt_of_lt_of_le (by positivity) hh'
  have hlen : (K:ℝ)*h/2 ≤ X.length := hK.trans (by exact_mod_cast drop_length K X)
  have a₁ : h/3 ≤ (X.length:ℝ)/((K+1:ℕ):ℝ) := by
    rw [le_div_iff₀ (by positivity),k₃]
    nlinarith
  have a₂ : (Λ*((K+1:ℕ):ℝ)+1)*(r+1) ≤ 12*(Λ*(l*r)) := by
    have b₁ : Λ*((K+1:ℕ):ℝ)+1 ≤ 6*(Λ*l) := by nlinarith
    calc (Λ*((K+1:ℕ):ℝ)+1)*(r+1) ≤ 6*(Λ*l)*(2*r) := by gcongr; linarith
      _ = _ := by ring
  have a₃ : Λ ≤ Λ*(l*r) := le_mul_of_one_le_right (by linarith) (by nlinarith)
  have a₄ : 13*(Λ*(l*r)) ≤ 1/(12*α) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have a₅ : 1/(2*α)/3 = 2*(1/(12*α)) := by field_simp; norm_num
  linarith

end TetrominoDeposition.Mix
