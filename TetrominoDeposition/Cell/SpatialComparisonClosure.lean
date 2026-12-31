/-
Le Chen. The spatial comparison at two ages.
-/
module

public import TetrominoDeposition.Cell.ComparisonTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

universe v

namespace Competition

open SpatialTest

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {t S T : Time} {i : ℤ} {w β z : ℝ} {V : ℝ → ℝ} {k₁ k₂ : ℕ}

omit [IsProbabilityMeasure P] in
lemma union_real {ι : Type*} (I : Finset ι) (E : ι → Set Ω) {q : ℝ}
    (h : ∀ j ∈ I, P.real (E j) ≤ q) : P.real (⋃ j ∈ I, E j) ≤ I.card * q :=
  (measureReal_biUnion_finset_le I E).trans
    ((Finset.sum_le_sum h).trans (by rw [Finset.sum_const, nsmul_eq_mul]))

/-- The words of the two boxes of a realization. -/
def wordsBad (N : Ω → Counts) (B : Ω → Bits) (t S T : Time) (i : ℤ) (k₁ k₂ : ℕ) (w β z ε : ℝ)
    (V : ℝ → ℝ) (A : Tag → Set Time) (ω : Ω) : Prop :=
  Bad i k₁ k₂ w β z ε S V
    (boxLetters (t-S) t (near i k₁) (region A (fieldOf (N ω) (B ω))))
    (boxLetters (t-T) (t-S) (wide i k₁ k₂) (region A (fieldOf (N ω) (B ω))))

/-- The probability of a failure. The number q bounds each constituent. -/
lemma bad_le (h : MarkedClocks α P N B) (hST : S ≤ T) {A : Tag → Set Time}
    (hA₁ : ∀ p : Tag, p.1 ∈ near i k₁ → Ioc (t-S) t ⊆ A p)
    (hA₂ : ∀ p : Tag, p.1 ∈ wide i k₁ k₂ → Ioc (t-T) (t-S) ⊆ A p) {ε q : ℝ}
    (d₁ : ∀ x : ℤ, P.real {ω | chain (N ω) (t-S) k₁ x (Ioc (t-S) t)} ≤ q)
    (d₂ : ∀ x : ℤ, P.real {ω | chain (N ω) (t-T) k₂ x (Ioc (t-T) (t-S))} ≤ q)
    (m₁ : ∀ u ∈ ({w,β,z} : Finset ℝ), |(∫ ω, scoreFromZero N (marks ∘ B) .output u 0 (t-(t-S)) ω ∂P) -
      S*V u| ≤ ε/2)
    (r₁ : ∀ u ∈ ({w,β,z} : Finset ℝ), ∀ x : ℤ, P.real {ω | ε/2 ≤
      |lineScore (N ω) (marks (B ω)) x ⟨(t-S,t),tsub_le_self⟩ .output u -
        ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 (t-(t-S)) ω ∂P|} ≤ q)
    (r₂ : ∀ u ∈ ({w,z} : Finset ℝ), ∀ x : ℤ, P.real {ω | ε/2 ≤
      |lineScore (N ω) (marks (B ω)) x ⟨(t-T,t-S),tsub_le_tsub_left hST t⟩ .output u -
        ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 ((t-S)-(t-T)) ω ∂P|} ≤ q)
    (hq : 0 ≤ q) :
    P.real {ω | wordsBad N B t S T i k₁ k₂ w β z ε V A ω} ≤ (8 + 5*(8*k₁+3)) * q := by
  classical
  let O : Finset ℤ := {i,i+1}
  let U₃ : Finset ℝ := {w,β,z}
  let U₂ : Finset ℝ := {w,z}
  let D₁ : ℤ → Set Ω := fun x => {ω | chain (N ω) (t-S) k₁ x (Ioc (t-S) t)}
  let D₂ : ℤ → Set Ω := fun x => {ω | chain (N ω) (t-T) k₂ x (Ioc (t-T) (t-S))}
  let R₁ : ℝ × ℤ → Set Ω := fun p => {ω | ε/2 ≤
    |lineScore (N ω) (marks (B ω)) p.2 ⟨(t-S,t),tsub_le_self⟩ .output p.1 -
      ∫ ω, scoreFromZero N (marks ∘ B) .output p.1 0 (t-(t-S)) ω ∂P|}
  let R₂ : ℝ × ℤ → Set Ω := fun p => {ω | ε/2 ≤
    |lineScore (N ω) (marks (B ω)) p.2 ⟨(t-T,t-S),tsub_le_tsub_left hST t⟩ .output p.1 -
      ∫ ω, scoreFromZero N (marks ∘ B) .output p.1 0 ((t-S)-(t-T)) ω ∂P|}
  have hsub : ∀ᵐ ω ∂P, wordsBad N B t S T i k₁ k₂ w β z ε V A ω →
      ω ∈ ((⋃ x ∈ O, D₁ x) ∪ ⋃ p ∈ U₃ ×ˢ O, R₁ p) ∪
        ((⋃ y ∈ near i k₁, D₂ y) ∪ ⋃ p ∈ U₂ ×ˢ near i k₁, R₂ p) := by
    filter_upwards [(depth_and_good h.1).2] with ω hn hb
    obtain ⟨L₁,h₁,_⟩ := schedule_exists hn.1 (t-S) t (near i k₁)
    obtain ⟨L₂,h₂,_⟩ := schedule_exists hn.1 (t-T) (t-S) (wide i k₁ k₂)
    have hTS : t-T ≤ t-S := tsub_le_tsub_left hST t
    rw [wordsBad, word_read hn.1 (B ω) tsub_le_self hA₁ h₁, word_read hn.1 (B ω) hTS hA₂ h₂] at hb
    have hi : i ∈ near i k₁ := Finset.mem_Icc.2 (by omega)
    by_contra hx
    simp only [mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and] at hx
    obtain ⟨⟨c₁,c₂⟩,c₃,c₄⟩ := hx
    have e₁ : ∀ u : ℝ, ∀ j ∈ O, excess (letters (B ω) L₁) u j =
        lineScore (N ω) (marks (B ω)) j ⟨(t-S,t),tsub_le_self⟩ .output u := by
      intro u j hj
      rw [excess, ← flow_word hn tsub_le_self (B ω) h₁ (near_one hj) (c₁ j hj)]
      exact run_score hn _ tsub_le_self j u
    have e₂ : ∀ u : ℝ, ∀ y ∈ near i k₁, excess (letters (B ω) L₂) u y =
        lineScore (N ω) (marks (B ω)) y ⟨(t-T,t-S),hTS⟩ .output u := by
      intro u y hy
      rw [excess, ← flow_word hn hTS (B ω) h₂ (near_wide hy) (c₃ y hy)]
      exact run_score hn _ hTS y u
    rcases hb with ⟨j,hj,g⟩|⟨u,hu,j,hj,g⟩|⟨y,hy,g⟩|⟨u,hu,y,hy,g⟩
    · exact c₁ j hj ((depth_word hn.1 (B ω) h₁ (near_one hj)).2 g)
    · rw [e₁ u j hj] at g
      have a : ¬ (ε/2 ≤ _) := c₂ (u,j) (Finset.mem_product.2 ⟨hu,hj⟩)
      rw [not_le] at a
      have b := m₁ u hu
      have := abs_sub_le (lineScore (N ω) (marks (B ω)) j ⟨(t-S,t),tsub_le_self⟩ .output u)
        (∫ ω, scoreFromZero N (marks ∘ B) .output u 0 (t-(t-S)) ω ∂P) (S*V u)
      dsimp only at a
      linarith
    · exact c₃ y hy ((depth_word hn.1 (B ω) h₂ (near_wide hy)).2 g)
    · rw [e₂ u y hy, e₂ u i hi] at g
      have a : ¬ (ε/2 ≤ _) := c₄ (u,y) (Finset.mem_product.2 ⟨hu,hy⟩)
      have b : ¬ (ε/2 ≤ _) := c₄ (u,i) (Finset.mem_product.2 ⟨hu,hi⟩)
      rw [not_le] at a b
      have := abs_sub_le (lineScore (N ω) (marks (B ω)) y ⟨(t-T,t-S),hTS⟩ .output u)
        (∫ ω, scoreFromZero N (marks ∘ B) .output u 0 ((t-S)-(t-T)) ω ∂P)
        (lineScore (N ω) (marks (B ω)) i ⟨(t-T,t-S),hTS⟩ .output u)
      rw [abs_sub_comm (∫ ω, scoreFromZero N (marks ∘ B) .output u 0 ((t-S)-(t-T)) ω ∂P)] at this
      dsimp only at a b
      linarith
  have cO : (O.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have c₃ : (U₃.card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
  have c₂ : (U₂.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have cn : ((near i k₁).card : ℝ) = 8*k₁+3 := by
    have : (near i k₁).card = 8*k₁+3 := by rw [near, Int.card_Icc]; omega
    rw [this]; push_cast; ring
  have u₁ := union_real (P:=P) O D₁ (q:=q) fun x _ => d₁ x
  have u₂ := union_real (P:=P) (U₃ ×ˢ O) R₁ (q:=q) fun p hp => r₁ p.1 (Finset.mem_product.1 hp).1 p.2
  have u₃ := union_real (P:=P) (near i k₁) D₂ (q:=q) fun x _ => d₂ x
  have u₄ := union_real (P:=P) (U₂ ×ˢ near i k₁) R₂ (q:=q)
    fun p hp => r₂ p.1 (Finset.mem_product.1 hp).1 p.2
  rw [Finset.card_product] at u₂ u₄
  push_cast at u₂ u₄
  rw [cn] at u₃ u₄
  have v₁ : (O.card:ℝ) * q ≤ 2*q := by gcongr
  have v₂ : (U₃.card:ℝ) * O.card * q ≤ 3*2*q := by gcongr
  have v₄ : (U₂.card:ℝ) * (8*k₁+3) * q ≤ 2*(8*k₁+3)*q := by gcongr
  have k0 : 0 ≤ (k₁:ℝ)*q := by positivity
  refine (real_event_le hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans ?_
  nlinarith

end Competition

open Competition SpatialTest

/-- Book, Chapter 15, for any two ages and signed slopes. -/
theorem spatialComparison {α : unitInterval} (hα : 0 < (α:ℝ)) : SpatialComparison.{v} α := by
  obtain ⟨V,hV⟩ := speed_exists.{v} α
  obtain ⟨K,hK,hdef⟩ := scoreDeficit.{v} α hα (1/2) (by norm_num)
  let G := gainBound α (1/2)
  have hG : 1 ≤ G := gainBound_ge α (by norm_num)
  let c₀ := 1/(8192*G^2)
  let c₁ := 1/(1+2048*K^2)
  let c := min c₀ c₁
  have hc₀ : 0 < c₀ := by positivity
  have hc₁ : 0 < c₁ := by positivity
  have hc : 0 < c := lt_min hc₀ hc₁
  have hc₁' : c₁ ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg K]
  have hc₀' : c₀ ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  refine ⟨12000,c,by norm_num,hc,?_⟩
  intro t l₁ l₂ S T hS hT i w β z hw₀ hw hz hz₁ Δ hΔ hΔ₁
  have hST : S ≤ T := min_le_max
  have hTt : T ≤ t := hT
  have hSt : S ≤ t := hST.trans hTt
  have s₁ : (1:ℝ) ≤ S := by exact_mod_cast hS
  have s₂ : (S:ℝ) ≤ T := by exact_mod_cast hST
  have t₁ : (1:ℝ) ≤ T := s₁.trans s₂
  have t₀ : (0:ℝ) < T := by linarith
  let X := (S:ℝ)^2*Δ^2/T
  have hX : 0 ≤ X := by positivity
  have hXS : X ≤ S*Δ := by
    rw [div_le_iff₀ t₀]
    calc (S:ℝ)^2*Δ^2 = (S*Δ)*(S*Δ) := by ring
      _ ≤ (S*Δ)*(T*1) := by gcongr
      _ = S*Δ*T := by ring
  have hXS' : X ≤ S := hXS.trans (by nlinarith)
  have hexp : c * (S:ℝ)^2 * Δ^2 / T = c*X := by simp only [X]; ring
  rw [hexp]
  let k₁ := ⌈73*(S:ℝ)⌉₊
  let k₂ := ⌈73*(T:ℝ)⌉₊
  have k₁l : 73*(S:ℝ) ≤ k₁ := Nat.le_ceil _
  have k₁u : (k₁:ℝ) ≤ 73*S+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have k₂l : 73*(T:ℝ) ≤ k₂ := Nat.le_ceil _
  have k₂u : (k₂:ℝ) ≤ 73*T+1 := (Nat.ceil_lt_add_one (by positivity)).le
  let A := box t T i (12000*T)
  by_cases big : 1 ≤ (S:ℝ)*Δ ∧ K*biasScale S ≤ (S:ℝ)*Δ/32
  · obtain ⟨big₁,big₂⟩ := big
    have hA₁ : ∀ p : Tag, p.1 ∈ near i k₁ → Ioc (t-S) t ⊆ A p := by
      intro p hp v hv
      rw [near, Finset.mem_Icc] at hp
      refine ⟨?_,(tsub_le_tsub_left hST t).trans_lt hv.1,hv.2⟩
      have h₁ : ((i:ℝ) - (4*k₁+1)) ≤ p.1 := by exact_mod_cast hp.1
      have h₂ : (p.1:ℝ) ≤ i + (4*k₁+1) := by exact_mod_cast hp.2
      rw [abs_le]; constructor <;> linarith
    have hA₂ : ∀ p : Tag, p.1 ∈ wide i k₁ k₂ → Ioc (t-T) (t-S) ⊆ A p := by
      intro p hp v hv
      rw [wide, Finset.mem_Icc] at hp
      refine ⟨?_,hv.1,hv.2.trans tsub_le_self⟩
      have h₁ : ((i:ℝ) - (4*k₁+1) - 4*k₂) ≤ p.1 := by exact_mod_cast hp.1
      have h₂ : (p.1:ℝ) ≤ i + (4*k₁+1) + 4*k₂ := by exact_mod_cast hp.2
      rw [abs_le]; constructor <;> linarith
    refine ⟨{x | Bad i k₁ k₂ w β z ((S:ℝ)*Δ/16) S V (boxLetters (t-S) t (near i k₁) (region A x))
      (boxLetters (t-T) (t-S) (wide i k₁ k₂) (region A x))},words_local A _ _ _ _ _ _ _,?_⟩
    intro Ω _ P _ N B h v hgap
    have ev : v = V := hV Ω P N B h
    rw [ev] at hgap
    constructor
    · filter_upwards [(depth_and_good h.1).2] with ω hn hlt
      by_contra hb
      obtain ⟨L₁,g₁,_⟩ := schedule_exists hn.1 (t-S) t (near i k₁)
      obtain ⟨L₂,g₂,_⟩ := schedule_exists hn.1 (t-T) (t-S) (wide i k₁ k₂)
      have hb' : ¬ Bad i k₁ k₂ w β z ((S:ℝ)*Δ/16) S V (Competition.letters (B ω) L₁)
          (Competition.letters (B ω) L₂) := by
        rw [← word_read hn.1 (B ω) tsub_le_self hA₁ g₁,
          ← word_read hn.1 (B ω) (tsub_le_tsub_left hST t) hA₂ g₂]
        exact hb
      have a₁ : l₁ = S ∨ l₁ = T := by
        rcases le_total l₁ l₂ with g|g
        · exact Or.inl (min_eq_left g).symm
        · exact Or.inr (max_eq_left g).symm
      have a₂ : l₂ = S ∨ l₂ = T := by
        rcases le_total l₁ l₂ with g|g
        · exact Or.inr (max_eq_right g).symm
        · exact Or.inl (min_eq_right g).symm
      exact absurd hlt (not_lt.2 (ordered_of_good hn hST hTt g₁ g₂ hw hz (by linarith) big₁ hgap
        hb' a₁ a₂))
    · let q := 2*Real.exp (-(c*X))
      have hq : 0 ≤ q := by positivity
      have small : ∀ Y : ℝ, X ≤ Y → Real.exp (-Y) ≤ q := by
        intro Y hY
        have e : Real.exp (-Y) ≤ Real.exp (-(c*X)) := by
          rw [Real.exp_le_exp, neg_le_neg_iff]
          have : c ≤ 1 := (min_le_left _ _).trans hc₀'
          nlinarith
        have := Real.exp_pos (-(c*X))
        simp only [q]; linarith
      have band : ∀ u, u = w ∨ u = β ∨ u = z → |u| ≤ 1/2 := by
        rintro u (rfl|rfl|rfl) <;> rw [abs_le] <;> constructor <;> linarith
      have tail : ∀ (a b : Time) (hab : a ≤ b), ((b-a : Time):ℝ) ≤ T → ∀ u, |u| ≤ 1/2 → ∀ x : ℤ,
          P.real {ω | (S:ℝ)*Δ/16/2 ≤ |lineScore (N ω) (marks (B ω)) x ⟨(a,b),hab⟩ .output u -
            ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 (b-a) ω ∂P|} ≤ q := by
        intro a b hab hd u hu x
        refine (window_tail h hα hab x hu (by positivity)).trans ?_
        have hm : X/2048 ≤ min (((S:ℝ)*Δ/16/2)^2 / (1 + ((b-a : Time):ℝ))) ((S:ℝ)*Δ/16/2) := by
          refine le_min ?_ ?_
          · rw [le_div_iff₀ (by positivity)]
            have e : X*T = (S:ℝ)^2*Δ^2 := div_mul_cancel₀ _ t₀.ne'
            calc X/2048*(1+((b-a : Time):ℝ)) ≤ X/2048*(2*T) := by gcongr; linarith
              _ = (X*T)/1024 := by ring
              _ = ((S:ℝ)*Δ/16/2)^2 := by rw [e]; ring
          · linarith
        have hcx : c*X ≤ min (((S:ℝ)*Δ/16/2)^2 / (1 + ((b-a : Time):ℝ))) ((S:ℝ)*Δ/16/2) /
            (4*G^2) :=
          calc c*X ≤ c₀*X := by gcongr; exact min_le_left _ _
            _ = X/2048/(4*G^2) := by simp only [c₀]; ring
            _ ≤ _ := by gcongr
        have he : Real.exp (-(min (((S:ℝ)*Δ/16/2)^2 / (1 + ((b-a : Time):ℝ))) ((S:ℝ)*Δ/16/2)) /
            (4*G^2)) ≤ Real.exp (-(c*X)) := by
          rw [Real.exp_le_exp, neg_div]; exact neg_le_neg hcx
        simp only [q]
        linarith
      have dS : (t-(t-S) : Time) = S := tsub_tsub_cancel_of_le hSt
      have dT : (((t-S)-(t-T) : Time):ℝ) ≤ T := by
        rw [NNReal.coe_sub (tsub_le_tsub_left hST t), NNReal.coe_sub hSt, NNReal.coe_sub hTt]
        linarith
      have hb := bad_le (V:=V) (w:=w) (β:=β) (z:=z) (i:=i) (k₁:=k₁) (k₂:=k₂) h hST hA₁ hA₂
        (ε:=(S:ℝ)*Δ/16) (q:=q)
        (fun x => (depth_tail h tsub_le_self x (T:=S) (by
          rw [NNReal.coe_sub hSt]; linarith) (by linarith) k₁l).trans (small S hXS'))
        (fun x => (depth_tail h (tsub_le_tsub_left hST t) x (T:=T) (by
          rw [NNReal.coe_sub hSt, NNReal.coe_sub hTt]; linarith) t₀ k₂l).trans
            (small T (hXS'.trans s₂)))
        (fun u hu => by
          have hu' : |u| ≤ 1/2 := band u (by simpa using hu)
          have hd := (hdef Ω P N B h u hu' 0 S).2
          rw [dS]
          have e : velocity P N (marks ∘ B) u = V u := congrFun ev u
          dsimp only at hd
          rw [e] at hd
          rw [abs_sub_comm, abs_of_nonneg hd.1]
          linarith [hd.2])
        (fun u hu x => tail (t-S) t tsub_le_self (by rw [dS]; exact s₂) u
          (band u (by simpa using hu)) x)
        (fun u hu x => tail (t-T) (t-S) (tsub_le_tsub_left hST t) dT u
          (band u (by
            rcases Finset.mem_insert.1 hu with g|g
            · exact Or.inl g
            · exact Or.inr (Or.inr (Finset.mem_singleton.1 g)))) x) hq
      refine hb.trans ?_
      have : (8 + 5*(8*(k₁:ℝ)+3)) * 2 ≤ 12000*(1+S)^2 := by nlinarith
      calc (8 + 5*(8*(k₁:ℝ)+3)) * q = ((8 + 5*(8*(k₁:ℝ)+3)) * 2) * Real.exp (-(c*X)) := by
            simp only [q]; ring
        _ ≤ 12000*(1+S)^2 * Real.exp (-(c*X)) := by gcongr
  · -- small scales: the sure event is the test
    refine ⟨univ,⟨univ,MeasurableSet.univ,preimage_univ.symm⟩,?_⟩
    intro Ω _ P _ N B h v hgap
    refine ⟨Filter.Eventually.of_forall fun _ _ => mem_univ _,?_⟩
    refine measureReal_le_one.trans ?_
    have key : 1/(2+(S:ℝ)) ≤ Real.exp 1 * Real.exp (-(c*X)) := by
      have hlog : 0 ≤ Real.log (2+(S:ℝ)) := Real.log_nonneg (by linarith)
      have bound : c*X ≤ 1 + Real.log (2+S) := by
        rw [not_and_or, not_le, not_le] at big
        rcases big with g|g
        · have : c ≤ 1 := (min_le_left _ _).trans hc₀'
          nlinarith
        · have hb : (S:ℝ)*Δ < 32*(K*biasScale S) := by linarith
          have hsq : ((S:ℝ)*Δ)^2 ≤ 1024*K^2*((1+S)*Real.log (2+S)) := by
            have e : biasScale S ^ 2 = (1+(S:ℝ))*Real.log (2+S) := Real.sq_sqrt (by positivity)
            calc ((S:ℝ)*Δ)^2 ≤ (32*(K*biasScale S))^2 := by gcongr
              _ = 1024*K^2*(biasScale S)^2 := by ring
              _ = _ := by rw [e]
          have hXl : X ≤ 2048*K^2*Real.log (2+S) := by
            rw [div_le_iff₀ t₀]
            calc (S:ℝ)^2*Δ^2 = ((S:ℝ)*Δ)^2 := by ring
              _ ≤ 1024*K^2*((1+S)*Real.log (2+S)) := hsq
              _ ≤ 1024*K^2*((2*T)*Real.log (2+S)) := by gcongr; linarith
              _ = _ := by ring
          have : c*X ≤ Real.log (2+S) := by
            calc c*X ≤ c₁*(2048*K^2*Real.log (2+S)) := by
                  gcongr; exact min_le_right _ _
              _ = (2048*K^2/(1+2048*K^2))*Real.log (2+S) := by simp only [c₁]; ring
              _ ≤ 1*Real.log (2+S) := by
                  gcongr
                  rw [div_le_one (by positivity)]; linarith
              _ = _ := one_mul _
          linarith
      have e : 1/(2+(S:ℝ)) = Real.exp (-Real.log (2+S)) := by
        rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
      rw [← Real.exp_add, e, Real.exp_le_exp]
      linarith
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    have hp := Real.exp_pos (-(c*X))
    have h3 : 1 ≤ (2+(S:ℝ))*(3*Real.exp (-(c*X))) := by
      have h5 := (div_le_iff₀ (show (0:ℝ) < 2+S by linarith)).1 key
      have h6 : Real.exp 1 * Real.exp (-(c*X)) * (2+(S:ℝ)) ≤ 3 * Real.exp (-(c*X)) * (2+(S:ℝ)) := by
        gcongr
      linarith
    have h4 : 3*(2+(S:ℝ)) ≤ 12000*(1+S)^2 := by nlinarith
    calc (1:ℝ) ≤ (2+(S:ℝ))*(3*Real.exp (-(c*X))) := h3
      _ = 3*(2+(S:ℝ))*Real.exp (-(c*X)) := by ring
      _ ≤ 12000*(1+S)^2*Real.exp (-(c*X)) := by gcongr

theorem comparisonSupply : ComparisonSupply.{v} := fun _ hα => spatialComparison hα

end TetrominoDeposition.Cell
