/-
Le Chen. The sum over the scales, the time bins and the space bins. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Costs.BoxCosts
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Costs

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (allowance)

variable {S : Scales} {v : ℝ → ℝ}

def SlabFit (X : AxisZ) (S : Scales) (w : ℝ) (F : Shape) (ε δ C : ℝ) (k : ℕ)
    (a T y u : ℝ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d → a ≤ time c → time d ≤ a+T → time c < time d →
    ∀ i j : ℤ,
      PairFit X w F ε δ (C*S.errB (time d-time c)*(allowance S T y u (time d-time c) i j)^k)
        (C*(allowance S T y u (time d-time c) i j)^k) c d i j

lemma PairFit.mono {X : AxisZ} {w ε δ b b' s s' : ℝ} {F : Shape} {c d : Layer} {i j : ℤ}
    (h : PairFit X w F ε δ b s c d i j) (hb : b ≤ b') (hs : s ≤ s') :
    PairFit X w F ε δ b' s' c d i j := by
  refine ⟨fun p hp => (sub_le_sub_left hb _).trans (h.1 p hp),fun h₁ h₂ => ?_⟩
  obtain ⟨p,hp,h₃,h₄,h₅⟩ := h.2 h₁ (hs.trans h₂)
  exact ⟨p,hp,h₃,h₄,h₅.trans (by linarith only [hb])⟩

lemma union_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℤ → Set Ω} {b : ℤ → ℝ} (hb : Summable b) (h₀ : ∀ i, 0 ≤ b i)
    (hE : ∀ i, P.real (E i) ≤ b i) : P.real (⋃ i, E i) ≤ ∑' i, b i := by
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg h₀) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg h₀ hb]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k))]
  exact ENNReal.ofReal_le_ofReal (hE k)

lemma square_summable : Summable fun l : ℤ => ((1+|(l:ℝ)|)^2)⁻¹ := by
  have h₀ : Summable fun n : ℕ => ((1+(n:ℝ))^2)⁻¹ := by
    have := (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two)
    refine this.congr fun n => ?_
    push_cast; rw [add_comm]
  refine Summable.of_nat_of_neg (h₀.congr fun n => ?_) (h₀.congr fun n => ?_)
  · simp
  · simp

/-- The width at the top scale against the width of a bin. -/
lemma width_ratio (hS : S.Physical v) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ L T : ℝ, 1 ≤ L → L ≤ T → S.errW T ≤ G*(2+T/L)*S.B L^2 := by
  have h₁ : 0 < S.B 1^2 := pow_pos (hS.pos 1 one_pos) 2
  have h₁' := (hS.pos 1 one_pos).ne'
  have ht := hS.t₀_pos
  have h₀ : 0 < S.B S.t₀^2 := pow_pos (hS.pos _ ht) 2
  refine ⟨1+S.B S.t₀^2/S.B 1^2,by have : 0 < S.B S.t₀^2/S.B 1^2 := (by positivity); linarith only [this],
    fun L T hL hLT => ?_⟩
  have hL₀ : 0 < L := by linarith only [hL]
  have hT₀ : 0 < T := hL₀.trans_le hLT
  have hBL : 0 < S.B L^2 := pow_pos (hS.pos L hL₀) 2
  have hTL : 0 < T/L := by positivity
  have hr : 0 < S.B S.t₀^2/S.B 1^2 := by positivity
  rcases le_or_gt S.t₀ L with h | h
  · have e : S.errW T = S.W T := by rw [Scales.errW,max_eq_right (h.trans hLT)]
    rw [e]
    refine (hS.upperWidth h hLT).trans (mul_le_mul_of_nonneg_right ?_ hBL.le)
    have : 0 ≤ S.B S.t₀^2/S.B 1^2*(2+T/L) := by positivity
    linarith only [this]
  · have e₁ := hS.upperWidth le_rfl (le_max_left S.t₀ T)
    have e₂ : max S.t₀ T/S.t₀ ≤ 2+T/L := by
      rw [div_le_iff₀ ht]
      have : T ≤ T/L*S.t₀ := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hL₀]
        exact mul_le_mul_of_nonneg_left h.le hT₀.le
      refine max_le ?_ ?_
      · have : 0 ≤ T/L*S.t₀ := by positivity
        linarith only [this,ht]
      · linarith only [this,ht]
    have e₃ : S.B 1^2 ≤ S.B L^2 := pow_le_pow_left₀ (hS.pos 1 one_pos).le
      (hS.mono (mem_Ioi.mpr one_pos) (mem_Ioi.mpr hL₀) hL) 2
    calc S.errW T ≤ max S.t₀ T/S.t₀*S.B S.t₀^2 := e₁
      _ ≤ (2+T/L)*S.B S.t₀^2 := mul_le_mul_of_nonneg_right e₂ h₀.le
      _ = S.B S.t₀^2/S.B 1^2*(2+T/L)*S.B 1^2 := by field_simp
      _ ≤ S.B S.t₀^2/S.B 1^2*(2+T/L)*S.B L^2 :=
          mul_le_mul_of_nonneg_left e₃ (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hBL.le
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith only [hr]

lemma exp_neg_four {x : ℝ} (hx : 0 < x) : Real.exp (-(4*Real.log x)) = (x^4)⁻¹ := by
  rw [Real.exp_neg]
  congr 1
  rw [show 4*Real.log x = Real.log (x^4) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

theorem slab_sum (hS : S.Physical v) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → AxisZ} {w ε δ C : ℝ} {F : Shape} {k : ℕ} (hC : 1 ≤ C)
    (hbox : ∀ L e z y : ℝ, 1 ≤ L → 1 ≤ y →
      P.real {ω | ¬ BoxFit (f ω) S w F ε δ C k L e z y} ≤ C*Real.exp (-y)) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ T a y u : ℝ, 1 ≤ T → 1 ≤ u →
      P.real {ω | ¬ SlabFit (f ω) S w F ε δ C' k a T y u} ≤ C'*Real.exp (-u) := by
  classical
  obtain ⟨G,hG,hwid⟩ := width_ratio hS
  let Z := ∑' l : ℤ, ((1+|(l:ℝ)|)^2)⁻¹
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  have hC₀ : 0 < C := by linarith only [hC]
  have h8 : (1:ℝ) ≤ 8^k := one_le_pow₀ (by norm_num)
  have hC8 : C ≤ C*8^k := le_mul_of_one_le_right hC₀.le h8
  have hCZ : 0 ≤ 2*C*G^2*Z := by positivity
  refine ⟨C*8^k+2*C*G^2*Z,by linarith only [hC,hC8,hCZ],fun T a y u hT hu => ?_⟩
  have hT₀ : 0 < T := by linarith only [hT]
  have hW := hS.errW_pos T
  obtain ⟨n₀,hn₁,hn₂⟩ := exists_nat_pow_near hT (by norm_num : (1:ℝ) < 2)
  let H : ℕ → ℝ := fun n => 2+T/2^n
  let U : ℕ → ℤ → ℝ := fun n l =>
    4*(u+Real.log (H n)+Real.log (2+|(l:ℝ)| * (S.B (2^n)^2/S.errW T)))
  let E : ℕ → ℕ → ℤ → Set Ω := fun n m l =>
    {ω | ¬ BoxFit (f ω) S w F ε δ C k (2^n) (a+m*2^n) (y+l*S.B (2^n)^2) (U n l)}
  have hpow : ∀ n : ℕ, (1:ℝ) ≤ 2^n := fun n => one_le_pow₀ (by norm_num)
  have hH : ∀ n, 2 ≤ H n := fun n => by
    have : 0 ≤ T/2^n := by positivity
    simp only [H]; linarith only [this]
  have hx₀ : ∀ (n : ℕ) (l : ℤ), 0 ≤ |(l:ℝ)| * (S.B (2^n)^2/S.errW T) := fun n l => by positivity
  have hU : ∀ n l, 1 ≤ U n l := fun n l => by
    have h₁ := Real.log_nonneg (show 1 ≤ H n by linarith only [hH n])
    have h₂ := Real.log_nonneg
      (show 1 ≤ 2+|(l:ℝ)| * (S.B (2^n)^2/S.errW T) by linarith only [hx₀ n l])
    simp only [U]; linarith only [h₁,h₂,hu]
  -- one bin
  have hE : ∀ n ∈ Finset.range (n₀+1), ∀ m l, P.real (E n m l) ≤
      C*G^2*Real.exp (-u)*((H n)^2)⁻¹*((1+|(l:ℝ)|)^2)⁻¹ := by
    intro n hn m l
    refine (hbox (2^n) (a+m*2^n) (y+l*S.B (2^n)^2) (U n l) (hpow n) (hU n l)).trans ?_
    have hnT : (2:ℝ)^n ≤ T := (pow_le_pow_right₀ (by norm_num)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans hn₁
    have hH₀ : 0 < H n := by linarith only [hH n]
    set x := 2+|(l:ℝ)| * (S.B (2^n)^2/S.errW T) with hx
    have hx2 : 2 ≤ x := by rw [hx]; linarith only [hx₀ n l]
    have hx0 : 0 < x := by linarith only [hx2]
    have e₁ : Real.exp (-(U n l)) = Real.exp (-(4*u))*((H n)^4)⁻¹*(x^4)⁻¹ := by
      rw [← exp_neg_four hH₀,← exp_neg_four hx0,← Real.exp_add,← Real.exp_add]
      congr 1; simp only [U]; ring
    have e₂ : Real.exp (-(4*u)) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by linarith only [hu])
    have e₃ : 1+|(l:ℝ)| ≤ G*H n*x := by
      have h₁ := hwid (2^n) T (hpow n) hnT
      have h₂ : |(l:ℝ)| ≤ G*H n*(|(l:ℝ)| * (S.B (2^n)^2/S.errW T)) := by
        have : 1 ≤ G*H n*(S.B (2^n)^2/S.errW T) := by
          rw [← mul_div_assoc,one_le_div hW]; exact h₁
        calc |(l:ℝ)| = |(l:ℝ)| * 1 := (mul_one _).symm
          _ ≤ |(l:ℝ)| * (G*H n*(S.B (2^n)^2/S.errW T)) :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = _ := by ring
      have h₃ : 1 ≤ G*H n := by
        have := mul_le_mul hG (hH n) (by norm_num) (by linarith only [hG])
        linarith only [this]
      rw [hx]; linarith only [h₂,h₃]
    have e₄ : (x^4)⁻¹ ≤ (G*H n)^2*((1+|(l:ℝ)|)^2)⁻¹ := by
      have h₁ := pow_le_pow_left₀ (by positivity) e₃ 2
      have h₂ : x^2 ≤ x^4 := pow_le_pow_right₀ (by linarith only [hx2]) (by norm_num)
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ (G*H n*x)^2 := h₁
        _ = x^2*(G*H n)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    rw [e₁]
    calc C*(Real.exp (-(4*u))*((H n)^4)⁻¹*(x^4)⁻¹)
        ≤ C*(Real.exp (-u)*((H n)^4)⁻¹*((G*H n)^2*((1+|(l:ℝ)|)^2)⁻¹)) := by gcongr
      _ = _ := by field_simp
  have hsl := square_summable
  have hEn : ∀ n ∈ Finset.range (n₀+1), ∀ m, P.real (⋃ l, E n m l) ≤
      C*G^2*Real.exp (-u)*((H n)^2)⁻¹*Z := by
    intro n hn m
    refine (union_int (hsl.mul_left _) (fun _ => by positivity) (hE n hn m)).trans ?_
    rw [tsum_mul_left]
  have hEm : ∀ n ∈ Finset.range (n₀+1),
      P.real (⋃ m ∈ Finset.range (⌊T/2^n⌋₊+1), ⋃ l, E n m l) ≤
        C*G^2*Real.exp (-u)*Z*(2^n/T) := by
    intro n hn
    have hH₀ : 0 < H n := by linarith only [hH n]
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun m _ => hEn n hn m).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    push_cast
    have h₁ : (⌊T/2^n⌋₊:ℝ)+1 ≤ H n := by
      have := Nat.floor_le (by positivity : 0 ≤ T/2^n)
      simp only [H]; linarith only [this]
    have h₂ : (H n)⁻¹ ≤ 2^n/T := by
      rw [inv_le_comm₀ hH₀ (by positivity),inv_div]
      simp only [H]; linarith only []
    calc _ ≤ H n*(C*G^2*Real.exp (-u)*((H n)^2)⁻¹*Z) :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = C*G^2*Real.exp (-u)*Z*(H n)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  -- every pair of layers belongs to a bin
  have incl : {ω | ¬ SlabFit (f ω) S w F ε δ (C*8^k+2*C*G^2*Z) k a T y u} ⊆
      ⋃ n ∈ Finset.range (n₀+1), ⋃ m ∈ Finset.range (⌊T/2^n⌋₊+1), ⋃ l, E n m l := by
    intro ω hω
    by_contra hno
    refine hω fun c d hc hd t₁ t₂ t₃ i j => ?_
    set h := time d-time c
    have hh : 0 < h := sub_pos.mpr t₃
    have hhT : h ≤ T := by simp only [h]; linarith only [t₁,t₂]
    obtain ⟨n,b₁,b₂,b₃,b₄⟩ : ∃ n : ℕ, ((2:ℝ)^n ≤ h ∨ (2:ℝ)^n = 1) ∧ h ≤ 2*2^n ∧
        (2:ℝ)^n ≤ max 1 h ∧ max 1 h ≤ 2*2^n := by
      rcases le_or_gt 1 h with h₁ | h₁
      · obtain ⟨n,e₁,e₂⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ) < 2)
        rw [pow_succ] at e₂
        refine ⟨n,.inl e₁,by linarith only [e₂],e₁.trans (le_max_right _ _),?_⟩
        rw [max_eq_right h₁]; linarith only [e₂]
      · refine ⟨0,.inr (pow_zero _),by rw [pow_zero]; linarith only [h₁],?_,?_⟩
        · rw [pow_zero]; exact le_max_left _ _
        · rw [max_eq_left h₁.le,pow_zero]; norm_num
    have hnT : (2:ℝ)^n ≤ T := b₃.trans (max_le hT hhT)
    have hn : n ∈ Finset.range (n₀+1) :=
      Finset.mem_range.mpr ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
        (hnT.trans_lt hn₂))
    have hL₀ : (0:ℝ) < 2^n := by positivity
    have hBL := hS.pos _ hL₀
    have hWL : 0 < S.B (2^n)^2 := pow_pos hBL 2
    obtain ⟨m,hm,m₁,m₂⟩ := time_index (R := T/2^n) hL₀ t₁
      (by rw [div_mul_cancel₀ _ hL₀.ne']; linarith only [t₂,t₃])
    -- the nearer end
    obtain ⟨x,hx,hmin⟩ : ∃ x : ℝ, (x = i ∨ x = j) ∧ min |(i:ℝ)-y| |(j:ℝ)-y| = |x-y| := by
      rcases min_choice |(i:ℝ)-y| |(j:ℝ)-y| with e | e
      · exact ⟨i,.inl rfl,e⟩
      · exact ⟨j,.inr rfl,e⟩
    let l : ℤ := ⌊(x-y)/S.B (2^n)^2⌋
    have l₁ : (l:ℝ)*S.B (2^n)^2 ≤ x-y := (le_div_iff₀ hWL).mp (Int.floor_le _)
    have l₂ : x-y < (l+1)*S.B (2^n)^2 := (div_lt_iff₀ hWL).mp (Int.lt_floor_add_one _)
    have l₃ : |x-(y+l*S.B (2^n)^2)| ≤ S.B (2^n)^2 := by
      rw [abs_le]; constructor <;> [linarith only [l₁,hWL]; linarith only [l₂]]
    have l₄ : |(l:ℝ)| * S.B (2^n)^2 ≤ |x-y|+S.B (2^n)^2 := by
      have e : |(l:ℝ)| * S.B (2^n)^2 = |(x-y)-(x-(y+l*S.B (2^n)^2))| := by
        rw [show (x-y)-(x-(y+l*S.B (2^n)^2)) = l*S.B (2^n)^2 by ring,abs_mul,abs_of_pos hWL]
      rw [e]
      exact (abs_sub _ _).trans (add_le_add le_rfl l₃)
    have hg : BoxFit (f ω) S w F ε δ C k (2^n) (a+m*2^n) (y+l*S.B (2^n)^2) (U n l) := by
      by_contra hh
      exact hno (mem_biUnion hn (mem_biUnion hm (mem_iUnion.mpr ⟨l,hh⟩)))
    have g := hg c d hc hd m₁ m₂ t₃ b₁ b₂ i j
      (hx.imp (fun e => by rw [← e]; exact l₃) fun e => by rw [← e]; exact l₃)
    -- the allowance
    set A := allowance S T y u h i j with hA
    have hmax : 0 < max 1 h := lt_max_of_lt_left one_pos
    have p₁ : Real.log (H n) ≤ 2*Real.log (2+T/max 1 h) := by
      have hq : 0 < T/max 1 h := by positivity
      have e₁ : T/2^n ≤ 2*(T/max 1 h) := by
        rw [div_le_iff₀ hL₀,mul_assoc,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hmax]
        have := mul_le_mul_of_nonneg_left b₄ hT₀.le
        linarith only [this]
      rw [show 2*Real.log (2+T/max 1 h) = Real.log ((2+T/max 1 h)^2) by
        rw [Real.log_pow]; norm_num]
      refine Real.log_le_log (by linarith only [hH n]) ?_
      have := sq_nonneg (T/max 1 h)
      simp only [H]
      linarith only [e₁,this,hq]
    have p₂ : Real.log (2+|(l:ℝ)| * (S.B (2^n)^2/S.errW T)) ≤
        2*Real.log (2+min |(i:ℝ)-y| |(j:ℝ)-y|/S.errW T) := by
      rw [hmin]
      have hq : 0 ≤ |x-y|/S.errW T := by positivity
      have hWT : S.B (2^n)^2 ≤ S.errW T := hS.W_mono hL₀ (hnT.trans (le_max_right _ _))
      have e₁ : |(l:ℝ)| * (S.B (2^n)^2/S.errW T) ≤ |x-y|/S.errW T+1 := by
        rw [← mul_div_assoc,div_add_one hW.ne']
        exact div_le_div_of_nonneg_right (l₄.trans (add_le_add le_rfl hWT)) hW.le
      rw [show 2*Real.log (2+|x-y|/S.errW T) = Real.log ((2+|x-y|/S.errW T)^2) by
        rw [Real.log_pow]; norm_num]
      refine Real.log_le_log (by linarith only [hx₀ n l]) ?_
      have := sq_nonneg (|x-y|/S.errW T)
      linarith only [e₁,this,hq]
    have hUA : U n l ≤ 8*A := by
      simp only [U,hA,allowance]
      linarith only [p₁,p₂,hu]
    have hUk : (U n l)^k ≤ 8^k*A^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith only [hU n l]) hUA k
    have hA₀ : 0 ≤ A := by linarith only [hUA,hU n l]
    have hAk : 0 ≤ A^k := pow_nonneg hA₀ k
    have hC' : C*8^k ≤ C*8^k+2*C*G^2*Z := by linarith only [hCZ]
    have r₁ : C*(U n l)^k ≤ (C*8^k+2*C*G^2*Z)*A^k := by
      calc _ ≤ C*(8^k*A^k) := mul_le_mul_of_nonneg_left hUk hC₀.le
        _ = C*8^k*A^k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC' hAk
    refine g.mono ?_ r₁
    have r₂ : S.B (2^n) ≤ S.errB h := by
      have hle : (2:ℝ)^n ≤ max S.t₀ h := b₃.trans (max_le_max hS.t₀_ge le_rfl)
      exact hS.mono (mem_Ioi.mpr hL₀) (mem_Ioi.mpr (hL₀.trans_le hle)) hle
    calc C*S.B (2^n)*(U n l)^k = S.B (2^n)*(C*(U n l)^k) := by ring
      _ ≤ S.errB h*((C*8^k+2*C*G^2*Z)*A^k) :=
          mul_le_mul r₂ r₁ (mul_nonneg hC₀.le (pow_nonneg (by linarith only [hU n l]) k))
            (hBL.le.trans r₂)
      _ = _ := by ring
  have hgeo : ∑ n ∈ Finset.range (n₀+1), (2:ℝ)^n ≤ 2*T := by
    have h₁ := geom_sum_eq (show (2:ℝ) ≠ 1 by norm_num) (n₀+1)
    rw [h₁,pow_succ]
    linarith only [hn₁]
  calc _ ≤ P.real (⋃ n ∈ Finset.range (n₀+1), ⋃ m ∈ Finset.range (⌊T/2^n⌋₊+1), ⋃ l, E n m l) :=
        measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑ n ∈ Finset.range (n₀+1), C*G^2*Real.exp (-u)*Z*(2^n/T) :=
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hEm)
    _ = C*G^2*Real.exp (-u)*Z/T*∑ n ∈ Finset.range (n₀+1), (2:ℝ)^n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ C*G^2*Real.exp (-u)*Z/T*(2*T) := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 2*C*G^2*Z*Real.exp (-u) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (by have : 0 ≤ C*8^k := (by positivity); linarith only [this]) (Real.exp_pos _).le

end TetrominoDeposition.Shells.Costs
