/-
Le Chen. The slab words for one early place of the launch. Before the launch o is ahead of z
by w and all counts are near the mean. After it z leads all sites by a margin that repairs the
first part. Then z leads in the whole slab. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.BoxSumTarget
public import TetrominoDeposition.Mix.SlabJoin

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n w W K : ℕ} {o z : ι} {μ s θ v : ℝ}

/-- The exponential moment of a centred count, for a tilt of either sign. -/
lemma centred_moment (i : ι) (hμ : μ = n/Fintype.card ι) (hθ : |θ| ≤ 1) :
    ∑ f : Fin n → ι, Real.exp (θ*(tally f i-μ)) ≤
      (Fintype.card ι:ℝ)^n*Real.exp (μ*θ^2) := by
  have hc : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  set L : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hL
  have he : Real.exp θ ≤ 1+θ+θ^2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hθ)).2]
  have h₁ : L-1+Real.exp θ ≤ L*Real.exp ((θ+θ^2)/L) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((θ+θ^2)/L)) (by linarith : 0 ≤ L)
    have e : L*((θ+θ^2)/L+1) = θ+θ^2+L := by field_simp
    linarith
  have h₂ : ∑ f : Fin n → ι, Real.exp (θ*(tally f i-μ)) =
      Real.exp (-(θ*μ))*(L-1+Real.exp θ)^n := by
    rw [← tally_moment n i θ,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h₂]
  have h₃ : (L-1+Real.exp θ)^n ≤ (L*Real.exp ((θ+θ^2)/L))^n :=
    pow_le_pow_left₀ (by linarith [Real.exp_pos θ]) h₁ n
  refine (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_pow,← Real.exp_natCast_mul,mul_left_comm,← Real.exp_add]
  congr 2
  rw [hμ]
  field_simp
  ring

/-- Both tails of one count. -/
lemma count_tail (i : ι) (hμ : μ = n/Fintype.card ι) (h0 : 0 < μ) (hs : 0 ≤ s) (hs' : s ≤ 2*μ) :
    ((univ.filter fun f : Fin n → ι => s < |(tally f i:ℝ)-μ|).card : ℝ) ≤
      2*((Fintype.card ι:ℝ)^n*Real.exp (-(s^2/(4*μ)))) := by
  have side {θ : ℝ} (hθ : |θ| = s/(2*μ)) :
      ((univ.filter fun f : Fin n → ι => s^2/(2*μ) ≤ θ*(tally f i-μ)).card : ℝ) ≤
        (Fintype.card ι:ℝ)^n*Real.exp (-(s^2/(4*μ))) := by
    have h1 : |θ| ≤ 1 := by rw [hθ]; exact (div_le_one (by positivity)).2 hs'
    have hm := centred_moment i hμ h1
    have hk : ((univ.filter fun f : Fin n → ι => s^2/(2*μ) ≤ θ*(tally f i-μ)).card : ℝ)*
        Real.exp (s^2/(2*μ)) ≤ ∑ f : Fin n → ι, Real.exp (θ*(tally f i-μ)) := by
      rw [← nsmul_eq_mul,← sum_const]
      refine (sum_le_sum fun f hf => Real.exp_le_exp.2 (mem_filter.1 hf).2).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Real.exp_pos _).le)
    have h₂ := hk.trans hm
    rw [← le_div_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub] at h₂
    refine h₂.trans (le_of_eq ?_)
    congr 2
    rw [← sq_abs θ,hθ]
    field_simp
    ring
  have hp : 0 ≤ s/(2*μ) := by positivity
  have h₁ := side (θ:=s/(2*μ)) (abs_of_nonneg hp)
  have h₂ := side (θ:=-(s/(2*μ))) (by rw [abs_neg,abs_of_nonneg hp])
  have hc : (univ.filter fun f : Fin n → ι => s < |(tally f i:ℝ)-μ|) ⊆
      (univ.filter fun f : Fin n → ι => s^2/(2*μ) ≤ s/(2*μ)*(tally f i-μ)) ∪
      (univ.filter fun f : Fin n → ι => s^2/(2*μ) ≤ -(s/(2*μ))*(tally f i-μ)) := by
    intro f hf
    have hf := (mem_filter.1 hf).2
    have key {x : ℝ} (hx : s ≤ x) : s^2/(2*μ) ≤ s/(2*μ)*x := by
      have := mul_le_mul_of_nonneg_left hx hp
      refine le_trans (le_of_eq ?_) this
      ring
    rcases lt_abs.1 hf with h|h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _,key h.le⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _,(key h.le).trans (le_of_eq (by ring))⟩)
  have h₃ : ((univ.filter fun f : Fin n → ι => s < |(tally f i:ℝ)-μ|).card : ℝ) ≤ _ :=
    Nat.cast_le.2 ((card_le_card hc).trans (card_union_le _ _))
  push_cast at h₃
  linarith

/-- The words with at most as many letters z as letters o are at least half of all words. -/
lemma half_share (n : ℕ) (o z : ι) : (Fintype.card ι:ℝ)^n ≤
    2*((univ.filter fun f : Fin n → ι => tally f z ≤ tally f o).card : ℝ) := by
  have hs : (univ.filter fun f : Fin n → ι => tally f o ≤ tally f z).card ≤
      (univ.filter fun f : Fin n → ι => tally f z ≤ tally f o).card := by
    refine card_le_card_of_injOn (fun f => Equiv.swap o z ∘ f) (fun f hf => ?_)
      fun f _ g _ h => (Equiv.swap o z).injective.comp_left h
    have hf := (mem_filter.1 hf).2
    have h₁ := tally_perm (Equiv.swap o z) f o
    have h₂ := tally_perm (Equiv.swap o z) f z
    rw [Equiv.swap_apply_left] at h₁
    rw [Equiv.swap_apply_right] at h₂
    exact mem_filter.2 ⟨mem_univ _,by rw [h₁,h₂]; exact hf⟩
  have hc : (univ : Finset (Fin n → ι)) ⊆ (univ.filter fun f => tally f o ≤ tally f z) ∪
      (univ.filter fun f => tally f z ≤ tally f o) := fun f _ => by
    rcases le_total (tally f o) (tally f z) with h|h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _,h⟩)
  have h := (card_le_card hc).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at h
  have : Fintype.card ι^n ≤ 2*(univ.filter fun f : Fin n → ι => tally f z ≤ tally f o).card := by
    omega
  exact_mod_cast this

/-- The words in which z leads all sites are at least the share 1/L. -/
lemma top_share (n : ℕ) (z : ι) : (Fintype.card ι:ℝ)^n ≤ Fintype.card ι*
    ((univ.filter fun f : Fin n → ι => ∀ j, tally f j ≤ tally f z).card : ℝ) := by
  let A := fun z' : ι => univ.filter fun f : Fin n → ι => ∀ j, tally f j ≤ tally f z'
  have hs (z' : ι) : (A z').card ≤ (A z).card := by
    refine card_le_card_of_injOn (fun f => Equiv.swap z' z ∘ f) (fun f hf => ?_)
      fun f _ g _ h => (Equiv.swap z' z).injective.comp_left h
    have hf := (mem_filter.1 hf).2
    refine mem_filter.2 ⟨mem_univ _,fun j => ?_⟩
    obtain ⟨i,rfl⟩ := (Equiv.swap z' z).surjective j
    have h₁ := tally_perm (Equiv.swap z' z) f z'
    rw [Equiv.swap_apply_left] at h₁
    rw [tally_perm,h₁]
    exact hf i
  have hc : (univ : Finset (Fin n → ι)) ⊆ univ.biUnion A := fun f _ => by
    obtain ⟨z',_,hm⟩ := exists_max_image univ (tally f) ⟨z,mem_univ _⟩
    exact mem_biUnion.2 ⟨z',mem_univ _,mem_filter.2 ⟨mem_univ _,fun j => hm j (mem_univ _)⟩⟩
  have h := (card_le_card hc).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ (A z).card fun z' _ => hs z'))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,card_univ,smul_eq_mul] at h
  exact_mod_cast h

omit [Fintype ι] in
/-- The cost of w more letters x, for any set of words with at most T letters x. -/
lemma insert_card (x : ι) {T : ℕ} {F : Finset (Fin n → ι)} {G : Finset (Fin (n+w) → ι)}
    (hT : ∀ f ∈ F, tally f x ≤ T)
    (hG : ∀ (S : Finset (Fin (n+w))) (hS : S.card = w), ∀ f ∈ F, fillIn hS x f ∈ G) :
    (n+w).choose w*F.card ≤ (T+w).choose w*G.card := by
  let G' := G.filter fun g => tally g x ≤ T+w
  let r := fun (S : Finset (Fin (n+w))) (g : Fin (n+w) → ι) => ∀ k ∈ S, g k = x
  have h₁ : ∀ S ∈ powersetCard w (univ : Finset (Fin (n+w))),
      F.card ≤ (G'.filter fun g => r S g).card := by
    intro S hS
    have hc := (mem_powersetCard.1 hS).2
    refine card_le_card_of_injOn (fillIn hc x) (fun f hf => ?_) (fill_inj hc x).injOn
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨hG S hc f hf,?_⟩,fun k hk => ?_⟩)
    · simpa [tally_fill] using hT f hf
    · simp [fillIn,hk]
  have h₂ : ∀ g ∈ G', ((powersetCard w (univ : Finset (Fin (n+w)))).filter fun S => r S g).card ≤
      (T+w).choose w := by
    intro g hg
    have e : ((powersetCard w (univ : Finset (Fin (n+w)))).filter fun S => r S g) =
        powersetCard w (univ.filter fun k => g k = x) := by
      ext S
      simp only [mem_filter,mem_powersetCard,true_and,r,subset_iff,mem_univ,implies_true]
      exact and_comm
    rw [e,card_powersetCard]
    exact Nat.choose_le_choose w (mem_filter.1 hg).2
  calc (n+w).choose w*F.card
      = ∑ S ∈ powersetCard w (univ : Finset (Fin (n+w))), F.card := by simp
    _ ≤ ∑ S ∈ powersetCard w (univ : Finset (Fin (n+w))), (G'.filter fun g => r S g).card :=
        sum_le_sum h₁
    _ = ∑ g ∈ G', ((powersetCard w (univ : Finset (Fin (n+w)))).filter fun S => r S g).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ G'.card*(T+w).choose w := sum_le_card_nsmul _ _ _ h₂
    _ ≤ (T+w).choose w*G.card := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))

/-- The ratio of the two binomial numbers, for words of any length. -/
lemma choose_cost {L T : ℕ} (hL : 0 < L) (hn : 0 < n) (hμ : μ = n/L) (hT : (T:ℝ) ≤ μ+s) (w : ℕ) :
    (L:ℝ)^w*((T+w).choose w : ℝ) ≤ Real.exp (w*((s+w)/μ))*((n+w).choose w : ℝ) := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < μ := by rw [hμ]; positivity
  have hm : L*μ = n := by rw [hμ]; field_simp
  have step : ∀ j ≤ w, (L:ℝ)^j*((T+1).ascFactorial j : ℝ) ≤
      Real.exp (j*((s+w)/μ))*((n+1).ascFactorial j : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : (j:ℝ)+1 ≤ w := by exact_mod_cast hj
      have one : (L:ℝ)*(T+1+j) ≤ Real.exp ((s+w)/μ)*(n+1+j) := by
        have h₁ : (L:ℝ)*(T+1+j) ≤ ((s+w)/μ+1)*n := by
          have : ((s+w)/μ+1)*n = (L:ℝ)*(μ+s+w) := by
            rw [← hm]
            field_simp
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) hl.le
        refine h₁.trans (mul_le_mul (Real.add_one_le_exp _) ?_ hn'.le (Real.exp_pos _).le)
        linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      have hh := mul_le_mul one (ih (by omega)) (by positivity) (by positivity)
      rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
      push_cast
      rw [show ((j:ℝ)+1)*((s+w)/μ) = (s+w)/μ+j*((s+w)/μ) by ring,Real.exp_add]
      refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_)) <;> ring
  have hh := step w le_rfl
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose] at hh
  push_cast at hh
  have hf : (0:ℝ) < w.factorial := by exact_mod_cast w.factorial_pos
  refine le_of_mul_le_mul_left ?_ hf
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_)) <;> ring

/-- The insertion of w letters x in terms of shares. -/
lemma insert_share (x : ι) {F : Finset (Fin n → ι)} {G : Finset (Fin (n+w) → ι)}
    (hμ : μ = n/Fintype.card ι) (h0 : 0 < μ) (hs : 0 ≤ s)
    (hT : ∀ f ∈ F, (tally f x:ℝ) ≤ μ+s)
    (hG : ∀ (S : Finset (Fin (n+w))) (hS : S.card = w), ∀ f ∈ F, fillIn hS x f ∈ G) :
    (Fintype.card ι:ℝ)^w*(F.card:ℝ) ≤ Real.exp (w*((s+w)/μ))*(G.card:ℝ) := by
  have hL : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨x⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h|h
    · rw [hμ,h] at h0
      simp at h0
    · exact h
  let T := ⌊μ+s⌋₊
  have h₁ : (((n+w).choose w:ℕ):ℝ)*F.card ≤ (((T+w).choose w:ℕ):ℝ)*G.card := by
    exact_mod_cast insert_card x (T:=T) (fun f hf => Nat.le_floor (hT f hf)) hG
  have h₂ := choose_cost hL hn hμ (Nat.floor_le (by linarith : 0 ≤ μ+s)) w
  have hc : (0:ℝ) < ((n+w).choose w:ℕ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left w n)
  refine le_of_mul_le_mul_left ?_ hc
  calc (((n+w).choose w:ℕ):ℝ)*((Fintype.card ι:ℝ)^w*F.card)
      = (Fintype.card ι:ℝ)^w*((((n+w).choose w:ℕ):ℝ)*F.card) := by ring
    _ ≤ (Fintype.card ι:ℝ)^w*((((T+w).choose w:ℕ):ℝ)*G.card) := by gcongr
    _ = ((Fintype.card ι:ℝ)^w*(((T+w).choose w:ℕ):ℝ))*G.card := by ring
    _ ≤ (Real.exp (w*((s+w)/μ))*(((n+w).choose w:ℕ):ℝ))*G.card := by gcongr
    _ = _ := by ring

/-- The first part: o is ahead of z by w, and no site is ahead of z by more than W. -/
def firstPart (n w W : ℕ) (o z : ι) : Finset (Fin n → ι) :=
  univ.filter fun f => tally f z+w ≤ tally f o ∧ ∀ j, tally f j ≤ tally f z+W

/-- The second part: z is ahead of all other sites by W. -/
def secondPart (n W : ℕ) (z : ι) : Finset (Fin n → ι) :=
  univ.filter fun f => ∀ j, j ≠ z → tally f j+W ≤ tally f z

lemma first_share (h : z ≠ o) (hμ : μ = n/Fintype.card ι) (h0 : 0 < μ) (hs : 0 ≤ s)
    (hs' : s ≤ 2*μ) (he : 8*Fintype.card ι*Real.exp (-(s^2/(4*μ))) ≤ 1) (hW : 2*s+w ≤ W) :
    (Fintype.card ι:ℝ)^(n+w) ≤
      4*Real.exp (w*((s+w)/μ))*((firstPart (n+w) w W o z).card : ℝ) := by
  let A := univ.filter fun f : Fin n → ι => tally f z ≤ tally f o
  let F := A.filter fun f => ∀ j, |(tally f j:ℝ)-μ| ≤ s
  let D := fun j : ι => univ.filter fun f : Fin n → ι => s < |(tally f j:ℝ)-μ|
  have hA : A ⊆ F ∪ univ.biUnion D := fun f hf => by
    by_cases hb : ∀ j, |(tally f j:ℝ)-μ| ≤ s
    · exact mem_union_left _ (mem_filter.2 ⟨hf,hb⟩)
    · push Not at hb
      obtain ⟨j,hj⟩ := hb
      exact mem_union_right _ (mem_biUnion.2 ⟨j,mem_univ _,mem_filter.2 ⟨mem_univ _,hj⟩⟩)
  have h₁ : (A.card:ℝ) ≤ F.card+∑ j, ((D j).card:ℝ) := by
    exact_mod_cast (card_le_card hA).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have h₂ : ∑ j, ((D j).card:ℝ) ≤
      Fintype.card ι*(2*((Fintype.card ι:ℝ)^n*Real.exp (-(s^2/(4*μ))))) := by
    refine (sum_le_sum fun j _ => count_tail j hμ h0 hs hs').trans (le_of_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
  have h₃ := half_share n o z
  have hp : (0:ℝ) ≤ (Fintype.card ι:ℝ)^n := by positivity
  have h₄ := mul_le_mul_of_nonneg_left he hp
  have hF : (Fintype.card ι:ℝ)^n ≤ 4*F.card := by
    change _ ≤ 2*(A.card:ℝ) at h₃
    nlinarith
  have hi := insert_share (w:=w) o (F:=F) (G:=firstPart (n+w) w W o z) hμ h0 hs
    (fun f hf => by linarith [(abs_le.1 ((mem_filter.1 hf).2 o)).2]) fun S hS f hf => by
      obtain ⟨hf,hb⟩ := mem_filter.1 hf
      have hf := (mem_filter.1 hf).2
      refine mem_filter.2 ⟨mem_univ _,?_,fun j => ?_⟩
      · simpa [tally_fill,h] using hf
      · have b₁ := (abs_le.1 (hb j)).2
        have b₂ := (abs_le.1 (hb z)).1
        have hr : (tally f j:ℝ)+w ≤ tally f z+W := by linarith
        have hr' : tally f j+w ≤ tally f z+W := by exact_mod_cast hr
        rw [tally_fill,tally_fill,ite_eq_right h]
        split_ifs <;> omega
  calc (Fintype.card ι:ℝ)^(n+w) = (Fintype.card ι:ℝ)^w*(Fintype.card ι:ℝ)^n := by
        rw [pow_add,mul_comm]
    _ ≤ (Fintype.card ι:ℝ)^w*(4*F.card) := by gcongr
    _ = 4*((Fintype.card ι:ℝ)^w*F.card) := by ring
    _ ≤ 4*(Real.exp (w*((s+w)/μ))*((firstPart (n+w) w W o z).card:ℝ)) := by linarith
    _ = _ := by ring

lemma second_share (z : ι) (W : ℕ) (hμ : μ = n/Fintype.card ι) (h0 : 0 < μ) (hs : 0 ≤ s)
    (hs' : s ≤ 2*μ) (he : 4*Fintype.card ι*Real.exp (-(s^2/(4*μ))) ≤ 1) :
    (Fintype.card ι:ℝ)^(n+W) ≤
      2*Fintype.card ι*Real.exp (W*((s+W)/μ))*((secondPart (n+W) W z).card : ℝ) := by
  let A := univ.filter fun f : Fin n → ι => ∀ j, tally f j ≤ tally f z
  let F := A.filter fun f => |(tally f z:ℝ)-μ| ≤ s
  let D := univ.filter fun f : Fin n → ι => s < |(tally f z:ℝ)-μ|
  have hA : A ⊆ F ∪ D := fun f hf => by
    rcases le_or_gt |(tally f z:ℝ)-μ| s with hb|hb
    · exact mem_union_left _ (mem_filter.2 ⟨hf,hb⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _,hb⟩)
  have h₁ : (A.card:ℝ) ≤ F.card+D.card := by
    exact_mod_cast (card_le_card hA).trans (card_union_le _ _)
  have h₂ : (D.card:ℝ) ≤ _ := count_tail z hμ h0 hs hs'
  have h₃ := top_share n z
  have hp : (0:ℝ) ≤ (Fintype.card ι:ℝ)^n := by positivity
  have h₄ := mul_le_mul_of_nonneg_left he hp
  have hc : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hF : (Fintype.card ι:ℝ)^n ≤ 2*Fintype.card ι*F.card := by
    change _ ≤ (Fintype.card ι:ℝ)*(A.card:ℝ) at h₃
    have := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_right h₂ _)) hc
    nlinarith
  have hi := insert_share (w:=W) z (F:=F) (G:=secondPart (n+W) W z) hμ h0 hs
    (fun f hf => by linarith [(abs_le.1 (mem_filter.1 hf).2).2]) fun S hS f hf => by
      have hf := (mem_filter.1 (mem_filter.1 hf).1).2
      refine mem_filter.2 ⟨mem_univ _,fun j hj => ?_⟩
      simpa [tally_fill,hj] using hf j
  calc (Fintype.card ι:ℝ)^(n+W) = (Fintype.card ι:ℝ)^W*(Fintype.card ι:ℝ)^n := by
        rw [pow_add,mul_comm]
    _ ≤ (Fintype.card ι:ℝ)^W*(2*Fintype.card ι*F.card) := by gcongr
    _ = 2*Fintype.card ι*((Fintype.card ι:ℝ)^W*F.card) := by ring
    _ ≤ 2*Fintype.card ι*(Real.exp (W*((s+W)/μ))*((secondPart (n+W) W z).card:ℝ)) := by gcongr
    _ = _ := by ring

omit [Fintype ι] in
lemma early_tally {a b : ℕ} (f : Fin a → ι) (g : Fin b → ι) (i : ι) :
    (univ.filter fun k : Fin (a+b) => k.val < a ∧ Fin.append f g k = i).card = tally f i := by
  unfold tally
  simp only [card_filter,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,
    Fin.val_natAdd,Fin.is_lt,true_and]
  simp

/-- The two parts together are slab words for the place a. -/
lemma parts_card {a b : ℕ} (h : z ≠ o) (hn : a+b+1 = Fintype.card ι*K) :
    (firstPart a w W o z).card*(secondPart b W z).card ≤ (placeWords (a+b) a w K o z).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => Fin.append q.1 q.2) (fun q hq => ?_) fun q _ r _ h => ?_
  · obtain ⟨h₁,h₂⟩ := mem_product.1 hq
    obtain ⟨_,hw,hj⟩ := mem_filter.1 h₁
    have hg := (mem_filter.1 h₂).2
    have top (j : ι) : tally (Fin.append q.1 q.2) j ≤ tally (Fin.append q.1 q.2) z := by
      by_cases hz : j = z
      · rw [hz]
      · rw [tally_append,tally_append]
        have := hj j
        have := hg j hz
        omega
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _,?_,fun j _ => top j,?_⟩)
    · rw [early_tally,early_tally]
      exact hw
    · change K ≤ tally (Fin.append q.1 q.2) z
      by_contra hK
      have ht := tally_total (Fin.append q.1 q.2)
      have hs := sum_le_card_nsmul univ (tally (Fin.append q.1 q.2)) (K-1) fun j _ =>
        (top j).trans (by omega)
      rw [ht,card_univ,smul_eq_mul] at hs
      have hL : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨z,o,h⟩
      obtain ⟨m,rfl⟩ : ∃ m, K = m+1 := ⟨K-1,by omega⟩
      rw [Nat.add_sub_cancel] at hs
      rw [Nat.mul_succ] at hn
      omega
  · refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simpa only [Fin.append_left] using congrFun h (Fin.castAdd b k)
    · simpa only [Fin.append_right] using congrFun h (Fin.natAdd a k)

/-- **One place.** The share of the slab words when both parts have room. -/
theorem place_share {n₁ n₂ : ℕ} {μ₁ μ₂ s₁ s₂ : ℝ} (h : z ≠ o)
    (hn : n₁+w+(n₂+W)+1 = Fintype.card ι*K)
    (hμ₁ : μ₁ = n₁/Fintype.card ι) (h₁ : 0 < μ₁) (hs₁ : 0 ≤ s₁) (hs₁' : s₁ ≤ 2*μ₁)
    (he₁ : 8*Fintype.card ι*Real.exp (-(s₁^2/(4*μ₁))) ≤ 1) (hW : 2*s₁+w ≤ W)
    (hμ₂ : μ₂ = n₂/Fintype.card ι) (h₂ : 0 < μ₂) (hs₂ : 0 ≤ s₂) (hs₂' : s₂ ≤ 2*μ₂)
    (he₂ : 4*Fintype.card ι*Real.exp (-(s₂^2/(4*μ₂))) ≤ 1) :
    (Fintype.card ι:ℝ)^(n₁+w+(n₂+W)) ≤
      8*Fintype.card ι*(Real.exp (w*((s₁+w)/μ₁))*Real.exp (W*((s₂+W)/μ₂)))*
        ((placeWords (n₁+w+(n₂+W)) (n₁+w) w K o z).card : ℝ) := by
  have a₁ := first_share h hμ₁ h₁ hs₁ hs₁' he₁ hW
  have a₂ := second_share z W hμ₂ h₂ hs₂ hs₂' he₂
  have a₃ : ((firstPart (n₁+w) w W o z).card:ℝ)*(secondPart (n₂+W) W z).card ≤
      (placeWords (n₁+w+(n₂+W)) (n₁+w) w K o z).card := by exact_mod_cast parts_card h hn
  rw [pow_add]
  refine (mul_le_mul a₁ a₂ (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a₃ (by positivity))
  ring

end TetrominoDeposition.Mix
