/-
Le Chen. BoxSum follows from SlabPlaces. Each old shape is spread over the binomial choices of
the layers and over all places of the launch. For one new word the weights of all old shapes
add up to at most a constant. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.LayerChoice

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The new words with the place a of the launch, b letters after it, and K layers in all. -/
def placedWords (n n' : ι → ℕ) (i o z : ι) (t t' : List (ι × (ι → ℕ))) (a b w K : ℕ) :
    Finset (List (ι × Bool)) :=
  (shapeWords n t ×ˢ (slabWords a b w o z).filter (fun f => K ≤ tally f z) ×ˢ
    shapeWords n' t').image fun q => q.1 ++ (i,true) :: (slabList a b o q.2.1 ++ q.2.2)

lemma placed_sub (n n' : ι → ℕ) (i o z : ι) (t t' : List (ι × (ι → ℕ))) (a b w K : ℕ) :
    placedWords n n' i o z t t' a b w K ⊆ movedWords n n' i o z t t' a b w :=
  image_subset_image (product_subset_product_right
    (product_subset_product_left (filter_subset _ _)))

lemma place_card {n a b : ℕ} (h : a+b = n) (w K : ℕ) (o z : ι) :
    ((slabWords a b w o z).filter fun f => K ≤ tally f z).card =
      (placeWords n a w K o z).card := by
  subst h
  have e (f : Fin (a+b) → ι) (j : ι) : tally (fun k => f (Fin.castAdd b k)) j =
      (univ.filter fun k : Fin (a+b) => k.val < a ∧ f k = j).card := by
    refine card_bij (fun k _ => Fin.castAdd b k) ?_ ?_ ?_
    · intro k hk
      simpa using (mem_filter.1 hk).2
    · intro k _ l _ hkl
      exact Fin.castAdd_injective _ _ hkl
    · intro k hk
      obtain ⟨h₁,h₂⟩ := (mem_filter.1 hk).2
      exact ⟨⟨k.val,h₁⟩,mem_filter.2 ⟨mem_univ _,h₂⟩,rfl⟩
  congr 1
  ext f
  simp only [slabWords,placeWords,mem_filter,mem_univ,true_and,e,and_assoc]

lemma placed_card {N a b : ℕ} (h : a+b = N) (n n' : ι → ℕ) (i o z : ι)
    (t t' : List (ι × (ι → ℕ))) (w K : ℕ) :
    (placedWords n n' i o z t t' a b w K).card =
      shapeCard n t * ((placeWords N a w K o z).card * shapeCard n' t') := by
  rw [placedWords,card_image_of_injOn,card_product,card_product,shapeWords_card,shapeWords_card,
    place_card h]
  rintro ⟨U,f,V⟩ hq ⟨U',f',V'⟩ hq' h
  have h₁ := (mem_shapeWords U n t).1 (mem_product.1 (mem_coe.1 hq)).1
  have h₂ := (mem_shapeWords U' n t).1 (mem_product.1 (mem_coe.1 hq')).1
  obtain ⟨e₁,e₂⟩ := List.append_inj h (by rw [word_size,word_size U',h₁,h₂])
  obtain ⟨e₃,e₄⟩ := List.append_inj (List.cons.inj e₂).2 (by simp only [slabList_length])
  exact Prod.ext e₁ (Prod.ext (slabList_inj a b o e₃) e₄)

end Words

variable {L : ℕ} [NeZero L] {α : unitInterval} {h : Time}

/-- One old shape and one choice of layers, against the new words for all places. -/
lemma move_places {C : ℝ} (n n' : ZMod L → ℕ) (k k' : ℕ) (D D' : Cuts (ZMod L))
    (i o z : ZMod L) (w K : ℕ) (hD : Fits n k D) (hD' : Fits n' k' D')
    (hK : lost k D + lost k' D' = K) (hK₀ : 0 < K)
    (hS : (K:ℝ)*(L:ℝ)^(L*K-1) ≤
      C*(L:ℝ)^2*∑ a ∈ range (L*K), ((placeWords (L*K-1) a w K o z).card : ℝ)) :
    (α:ℝ)*(K*Real.exp (-(costs n k D + costs n' k' D'))) *
        shapeMass α h (n,oldRuns D ++ (i,n') :: oldRuns D') ≤
      C*(L:ℝ)^3*∑ a ∈ range (L*K),
        ∑ W ∈ placedWords (fun j => n j - k) (fun j => n' j - k') i o z (newRuns D) (newRuns D')
          a (L*K-1-a) w K, wordMass α h W := by
  have hL : 0 < L := NeZero.pos L
  have hLK : 0 < L*K := Nat.mul_pos hL hK₀
  have h₁ := shape_cost n k D hD
  have h₂ := shape_cost n' k' D' hD'
  have e₁ := stays_lost n k D hD
  have e₂ := stays_lost n' k' D' hD'
  rw [ZMod.card] at h₁ h₂ e₁ e₂
  set c₁ := shapeCard n (oldRuns D)
  set c₂ := shapeCard n' (oldRuns D')
  set d₁ := shapeCard (fun j => n j - k) (newRuns D)
  set d₂ := shapeCard (fun j => n' j - k') (newRuns D')
  set S := stayCount (fun j => n j - k) (newRuns D) + (L*K-1) +
    stayCount (fun j => n' j - k') (newRuns D') with hSt
  set m := D.length + D'.length + 1 with hm
  set A := ∑ a ∈ range (L*K), ((placeWords (L*K-1) a w K o z).card : ℝ) with hA
  have new : ∑ a ∈ range (L*K), ∑ W ∈ placedWords (fun j => n j - k) (fun j => n' j - k') i o z
      (newRuns D) (newRuns D') a (L*K-1-a) w K, wordMass α h W =
        d₁*d₂*A*flatMass L α h S (m+1) := by
    rw [hA,mul_sum,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have hab : a + (L*K-1-a) = L*K-1 := by
      have := mem_range.1 ha
      omega
    have hW (W) (hW : W ∈ placedWords (fun j => n j - k) (fun j => n' j - k') i o z
        (newRuns D) (newRuns D') a (L*K-1-a) w K) : wordMass α h W = flatMass L α h S (m+1) := by
      obtain ⟨h₄,h₅⟩ := moved_shape (placed_sub _ _ _ _ _ _ _ _ _ _ _ hW)
      rw [mass_shape,h₄,h₅,hab]
      congr 1
      simp only [newRuns,List.length_map,hm]
    rw [sum_congr rfl hW,sum_const,placed_card hab,nsmul_eq_mul]
    push_cast
    ring
  have old : shapeMass α h (n,oldRuns D ++ (i,n') :: oldRuns D') =
      flatMass L α h (S+1) m * (c₁ * c₂ : ℕ) := by
    have h₄ : stayCount n (oldRuns D ++ (i,n') :: oldRuns D') = S+1 := by
      rw [stayCount_append,e₁,e₂]
      have := Nat.mul_add L (lost k D) (lost k' D')
      rw [hK] at this
      omega
    have h₅ : (oldRuns D ++ (i,n') :: oldRuns D').length = m := by
      simp [oldRuns,hm]
      omega
    simp only [shapeMass,h₄,h₅,shapeCard_append]
    rfl
  have card : K*(Real.exp (-(costs n k D + costs n' k' D')) * (c₁*c₂)) ≤
      C*(L:ℝ)^3*(d₁*d₂*A) := by
    have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    have e : (L:ℝ)^(L*lost k D) * (L:ℝ)^(L*lost k' D') = (L:ℝ)^(L*K-1) * L := by
      rw [← pow_add,← pow_succ,← Nat.mul_add,hK]
      congr 1
      omega
    calc _ = K*(Real.exp (-costs n k D) * c₁ * (Real.exp (-costs n' k' D') * c₂)) := by
          rw [neg_add,Real.exp_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg K)
      _ = (K*((L:ℝ)^(L*lost k D) * (L:ℝ)^(L*lost k' D')))*(d₁*d₂) := by ring
      _ = (K*(L:ℝ)^(L*K-1))*(L*(d₁*d₂)) := by rw [e]; ring
      _ ≤ (C*(L:ℝ)^2*A)*(L*(d₁*d₂)) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = _ := by ring
  have hf : 0 ≤ flatMass L α h S (m+1) := flat_nonneg _ _
  have hα : 0 ≤ 1-(α:ℝ) := sub_nonneg.2 α.2.2
  have hX : 0 ≤ C*(L:ℝ)^3*(d₁*d₂*A) := le_trans (by positivity) card
  rw [new,old]
  calc _ = ((α:ℝ)*flatMass L α h (S+1) m) *
        (K*(Real.exp (-(costs n k D + costs n' k' D')) * (c₁*c₂))) := by push_cast; ring
    _ = ((1-(α:ℝ))*flatMass L α h S (m+1)) *
        (K*(Real.exp (-(costs n k D + costs n' k' D')) * (c₁*c₂))) := by rw [flat_step]
    _ ≤ ((1-(α:ℝ))*flatMass L α h S (m+1)) * (C*(L:ℝ)^3*(d₁*d₂*A)) :=
        mul_le_mul_of_nonneg_left card (mul_nonneg hα hf)
    _ ≤ (1*flatMass L α h S (m+1)) * (C*(L:ℝ)^3*(d₁*d₂*A)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hf) hX
        linarith [α.2.1]
    _ = _ := by ring

/-- The choices of layers before and after the crossing launch. -/
abbrev Choice (ι : Type*) := (ℕ × Cuts ι) × (ℕ × Cuts ι)

section Choices

variable {ι : Type*} [Fintype ι] {a r Λ V : ℝ}

def Choice.count (c : Choice ι) : ℕ := lost c.1.1 c.1.2 + lost c.2.1 c.2.2

def Mark.plan (m : Mark ι) (c : Choice ι) (a b : ℕ) : Plan ι :=
  ⟨m.n,c.1.1,c.1.2,m.i,m.n',c.2.1,c.2.2,a,b⟩

def Mark.cost (m : Mark ι) (c : Choice ι) : ℝ :=
  costs m.n c.1.1 c.1.2 + costs m.n' c.2.1 c.2.2

def Mark.choices (r : ℝ) (m : Mark ι) : Finset (Choice ι) :=
  (layerSet r m.n ×ˢ layerChoices r m.t) ×ˢ (layerSet r m.n' ×ˢ layerChoices r m.t')

lemma sum_long (hr : 0 ≤ r) (t : List (ι × (ι → ℕ))) :
    0 ≤ (t.map fun p => longSpread r p.2).sum ∧
      ∀ p ∈ t, longSpread r p.2 ≤ (t.map fun p => longSpread r p.2).sum := by
  have h₀ (n : ι → ℕ) : 0 ≤ longSpread r n := by
    unfold longSpread
    split_ifs with h
    · have : 0 ≤ runMean n := hr.trans h
      unfold runSpread
      positivity
    · exact le_rfl
  refine ⟨List.sum_nonneg fun x hx => ?_,fun p hp => ?_⟩
  · obtain ⟨p,_,rfl⟩ := List.mem_map.1 hx
    exact h₀ _
  · refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨p,hp,rfl⟩)
    obtain ⟨p,_,rfl⟩ := List.mem_map.1 hx
    exact h₀ _

/-- The mean number of layers with the exponential of the cost, above the threshold K₀. -/
lemma mark_mean [Nonempty ι] (m : Mark ι) (ha : 0 < a) (ha' : a ≤ 1/8) (hr : 264 ≤ r)
    (hΛ : 1 ≤ Λ) (h₁ : a*Λ*(Fintype.card ι:ℝ)^2 ≤ 1) (h₂ : a*Λ*Fintype.card ι*r ≤ 1)
    (hm : RegularShape Λ r m.whole)
    (hV : V ≤ longLayers r m.whole.1 + (m.whole.2.map fun q => (longLayers r q.2 : ℝ)).sum)
    (hV' : 16 ≤ a*V) :
    Real.exp (-16)*(a*V)/8 ≤
      ∑ c ∈ (m.choices r).filter fun c => Real.exp (-16)*(a*V)/8 ≤ c.count,
        (m.plan c 0 0).weight a * (c.count * Real.exp (-m.cost c)) := by
  obtain ⟨_,hs,hl⟩ := hm
  have hr₀ : 0 ≤ r := by linarith
  have hc : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set ℓ := (Fintype.card ι : ℝ)
  simp only [Mark.whole,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at hs hl hV
  obtain ⟨p₁,p₂⟩ := sum_long hr₀ m.t
  obtain ⟨p₃,p₄⟩ := sum_long hr₀ m.t'
  have q₁ := (sum_long hr₀ [(m.i,m.n)]).1
  have q₂ := (sum_long hr₀ [(m.i,m.n')]).1
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at q₁ q₂
  have small (x : ℝ) (hx : x ≤ Λ*ℓ^2) : a*x ≤ 1 := by
    calc a*x ≤ a*(Λ*ℓ^2) := mul_le_mul_of_nonneg_left hx ha.le
      _ = a*Λ*ℓ^2 := by ring
      _ ≤ 1 := h₁
  have b₁ := (run_ample ha ha' hr m.n (small _ (by linarith))).prod
    (choices_ample ha ha' hr m.t fun p hp => small _ (by linarith [p₂ p hp]))
  have b₂ := (run_ample ha ha' hr m.n' (small _ (by linarith))).prod
    (choices_ample ha ha' hr m.t' fun p hp => small _ (by linarith [p₄ p hp]))
  have b := b₁.prod b₂
  have g (t : List (ι × (ι → ℕ))) : (t.map fun p => 8*a*longSpread r p.2 + 2*a*(1+r)).sum =
      8*a*(t.map fun p => longSpread r p.2).sum + t.length*(2*a*(1+r)) := by
    induction t with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      push_cast
      ring
  have g' (t : List (ι × (ι → ℕ))) :
      (t.map fun p => a*longLayers r p.2/2 - 4*a*longSpread r p.2).sum =
        a*(t.map fun p => (longLayers r p.2 : ℝ)).sum/2 -
          4*a*(t.map fun p => longSpread r p.2).sum := by
    induction t with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring
  rw [g,g,g',g'] at b
  set s₁ := (m.t.map fun p => longSpread r p.2).sum
  set s₂ := (m.t'.map fun p => longSpread r p.2).sum
  set v₁ := (m.t.map fun p => (longLayers r p.2 : ℝ)).sum
  set v₂ := (m.t'.map fun p => (longLayers r p.2 : ℝ)).sum
  have hsum : a*(longSpread r m.n + (s₁ + (longSpread r m.n' + s₂))) ≤ 1 := small _ hs
  have hrun : (2 + (m.t.length:ℝ) + m.t'.length)*(2*a*(1+r)) ≤ 8 := by
    have h₃ : 2 + (m.t.length:ℝ) + m.t'.length ≤ 2*(Λ*ℓ) := by nlinarith
    have h₄ : 2*a*(1+r) ≤ 4*a*r := by nlinarith
    calc _ ≤ 2*(Λ*ℓ)*(4*a*r) := mul_le_mul h₃ h₄ (by positivity) (by positivity)
      _ = 8*(a*Λ*ℓ*r) := by ring
      _ ≤ _ := by linarith
  let F : Choice ι → ℝ := fun c => (m.plan c 0 0).weight a * Real.exp (-m.cost c)
  have b' : Ample (m.choices r) F (fun c => (c.count:ℝ))
      (8*a*longSpread r m.n + 2*a*(1+r) + (8*a*s₁ + m.t.length*(2*a*(1+r))) +
        (8*a*longSpread r m.n' + 2*a*(1+r) + (8*a*s₂ + m.t'.length*(2*a*(1+r)))))
      (a*longLayers r m.n/2 - 4*a*longSpread r m.n + (a*v₁/2 - 4*a*s₁) +
        (a*longLayers r m.n'/2 - 4*a*longSpread r m.n' + (a*v₂/2 - 4*a*s₂))) := by
    have e₁ : F = fun x => cutWeight a (trials m.n) x.1.1 * Real.exp (-runCost m.n x.1.1) *
        (cutsWeight a x.1.2 * Real.exp (-(x.1.2.map fun p => runCost p.2.1 p.2.2).sum)) *
        (cutWeight a (trials m.n') x.2.1 * Real.exp (-runCost m.n' x.2.1) *
          (cutsWeight a x.2.2 * Real.exp (-(x.2.2.map fun p => runCost p.2.1 p.2.2).sum))) := by
      funext c
      simp only [F,Plan.weight,Mark.plan,Mark.cost,costs,neg_add,Real.exp_add]
      ring
    have e₂ : (fun c : Choice ι => (c.count:ℝ)) = fun x =>
        (x.1.1:ℝ) + ((x.1.2.map fun p => p.2.2).sum : ℕ) +
          ((x.2.1:ℝ) + ((x.2.2.map fun p => p.2.2).sum : ℕ)) := by
      funext c
      simp only [Choice.count,lost]
      push_cast
      ring
    rw [e₁,e₂]
    exact b
  have hE : 0 < Real.exp (-16) := Real.exp_pos _
  have mean := b'.mean
  have big : Real.exp (-16)*(a*V/4) ≤ ∑ c ∈ m.choices r, F c * c.count := by
    refine le_trans ?_ mean
    have hh : a*V/4 ≤ a*longLayers r m.n/2 - 4*a*longSpread r m.n + (a*v₁/2 - 4*a*s₁) +
        (a*longLayers r m.n'/2 - 4*a*longSpread r m.n' + (a*v₂/2 - 4*a*s₂)) := by
      have := mul_le_mul_of_nonneg_left hV ha.le
      linarith
    refine mul_le_mul (Real.exp_le_exp.2 ?_) hh (by linarith) (Real.exp_pos _).le
    linarith
  set K₀ := Real.exp (-16)*(a*V)/8
  have hK₀ : 0 ≤ K₀ := by positivity
  have low : ∑ c ∈ m.choices r, F c * c.count - K₀ ≤
      ∑ c ∈ (m.choices r).filter fun c => K₀ ≤ c.count, F c * c.count := by
    rw [← sum_filter_add_sum_filter_not (m.choices r) fun c => K₀ ≤ (c.count:ℝ)]
    have : ∑ c ∈ (m.choices r).filter fun c => ¬ K₀ ≤ (c.count:ℝ), F c * c.count ≤ K₀ := by
      calc _ ≤ ∑ c ∈ (m.choices r).filter fun c => ¬ K₀ ≤ (c.count:ℝ), F c * K₀ :=
            sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (not_le.1 (mem_filter.1 hc).2).le
              (b'.pos c (mem_filter.1 hc).1)
        _ ≤ ∑ c ∈ m.choices r, F c * K₀ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun c hc _ => mul_nonneg (b'.pos c hc) hK₀
        _ ≤ 1*K₀ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right b'.up hK₀
        _ = K₀ := one_mul _
    linarith
  calc K₀ = Real.exp (-16)*(a*V/4) - K₀ := by unfold K₀; ring
    _ ≤ ∑ c ∈ (m.choices r).filter fun c => K₀ ≤ c.count, F c * c.count := by linarith
    _ = _ := sum_congr rfl fun c _ => by
      change (m.plan c 0 0).weight a * Real.exp (-m.cost c) * c.count = _
      ring

lemma choice_mem {m : Mark ι} {c : Choice ι} (hr : 0 < r) (hm : RegularShape Λ r m.whole)
    (hc : c ∈ m.choices r) : (oldRuns c.1.2 = m.t ∧ oldRuns c.2.2 = m.t') ∧
      Fits m.n c.1.1 c.1.2 ∧ Fits m.n' c.2.1 c.2.2 := by
  obtain ⟨h₁,h₂⟩ := mem_product.1 hc
  obtain ⟨h₃,h₄⟩ := mem_product.1 h₁
  obtain ⟨h₅,h₆⟩ := mem_product.1 h₂
  obtain ⟨e₁,f₁⟩ := choices_mem h₄
  obtain ⟨e₂,f₂⟩ := choices_mem h₆
  obtain ⟨⟨r₁,r₂⟩,_⟩ := hm
  refine ⟨⟨e₁,e₂⟩,⟨layer_fit hr r₁ h₃,fun q hq => layer_fit hr ?_ (f₁ q hq)⟩,
    ⟨layer_fit hr ?_ h₅,fun q hq => layer_fit hr ?_ (f₂ q hq)⟩⟩
  · refine r₂ (q.1,q.2.1) (List.mem_append_left _ ?_)
    rw [← e₁]
    exact List.mem_map.2 ⟨q,hq,rfl⟩
  · exact r₂ (m.i,m.n') (List.mem_append_right _ List.mem_cons_self)
  · refine r₂ (q.1,q.2.1) (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))
    rw [← e₂]
    exact List.mem_map.2 ⟨q,hq,rfl⟩

end Choices

theorem boxSum_of (hS : SlabPlaces) : BoxSum := by
  obtain ⟨C₁,hC₁,hS⟩ := hS
  let e₀ := Real.exp 16
  have he₀ : 0 < e₀ := Real.exp_pos _
  refine ⟨8*e₀*Real.exp 4*C₁ + 264,by positivity,?_⟩
  intro L _ α h o a r V Λ w E S place ha ha' hΛ hc₁ hc₂ hr hV hw hinj hE hmk
  set C := 8*e₀*Real.exp 4*C₁ + 264 with hC
  have hmass (W : List (Label L)) : 0 ≤ wordMass α h W := by
    rw [mass_shape]
    exact flat_nonneg _ _
  have hC₀ : 0 < C := by positivity
  rcases E.eq_empty_or_nonempty with rfl|⟨m₀,hm₀⟩
  · rw [sum_empty,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun W _ => hmass W)
  have hL : 2 ≤ L := by
    by_contra! hh
    have h₁ : L = 1 := by
      have := NeZero.pos L
      omega
    subst h₁
    exact (hE m₀ hm₀).1 (Subsingleton.elim _ _)
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 1 ≤ Real.log (2*L) := by
    have h₁ : Real.log 4 ≤ Real.log (2*L) := Real.log_le_log (by norm_num) (by linarith)
    have h₂ : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9]
  have hC' : 264 ≤ C := by
    rw [hC]
    have : 0 < 8*e₀*Real.exp 4*C₁ := by positivity
    linarith
  have hCl : 264 ≤ C*Real.log (2*L) := by nlinarith
  have hr' : 264 ≤ r := hCl.trans hr
  have hV' : 16 ≤ a*V := by linarith
  have hΛL : 1 ≤ Λ*L := by nlinarith
  have hK (x : ℝ) (hx : 0 ≤ x) (hh : C*x ≤ a*V) : C₁*x ≤ Real.exp (-16)*(a*V)/8 := by
    have h₁ : 8*e₀*C₁ ≤ C := by
      have : 8*e₀*C₁*1 ≤ 8*e₀*C₁*Real.exp 4 :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp (by norm_num)) (by positivity)
      rw [hC]
      linarith
    have h₂ := (mul_le_mul_of_nonneg_right h₁ hx).trans hh
    rw [Real.exp_neg]
    change _ ≤ e₀⁻¹*(a*V)/8
    rw [le_div_iff₀ (by norm_num),inv_mul_eq_div,le_div_iff₀ he₀]
    linarith
  set K₀ := Real.exp (-16)*(a*V)/8 with hK₀
  have hK₀p : 0 < K₀ := by positivity
  let G : Mark (ZMod L) → Finset (Choice (ZMod L)) := fun m =>
    (m.choices r).filter fun c => K₀ ≤ c.count
  let X : Finset (Σ _ : Mark (ZMod L), Σ _ : Choice (ZMod L), ℕ) :=
    E.sigma fun m => (G m).sigma fun c => range (L*c.count)
  let P : (Σ _ : Mark (ZMod L), Σ _ : Choice (ZMod L), ℕ) → Plan (ZMod L) := fun x =>
    x.1.plan x.2.1 x.2.2 (L*x.2.1.count-1-x.2.2)
  let Z : (Σ _ : Mark (ZMod L), Σ _ : Choice (ZMod L), ℕ) → Finset (List (Label L)) := fun x =>
    placedWords (fun j => x.1.n j - x.2.1.1.1) (fun j => x.1.n' j - x.2.1.2.1) x.1.i o x.1.z
      (newRuns x.2.1.1.2) (newRuns x.2.1.2.2) x.2.2 (L*x.2.1.count-1-x.2.2) w x.2.1.count
  have hX (x) (hx : x ∈ X) : x.1 ∈ E ∧ x.2.1 ∈ x.1.choices r ∧ K₀ ≤ x.2.1.count ∧
      x.2.2 < L*x.2.1.count := by
    obtain ⟨h₁,h₂⟩ := mem_sigma.1 hx
    obtain ⟨h₃,h₄⟩ := mem_sigma.1 h₂
    exact ⟨h₁,(mem_filter.1 h₃).1,(mem_filter.1 h₃).2,mem_range.1 h₄⟩
  have hr₀ : 0 < r := by linarith
  -- each word made by x is made by its plan at the place read from the word
  have made (x) (hx : x ∈ X) (W) (hW : W ∈ Z x) :
      W ∈ S ∧ (P x).ok ∧ (P x).makes o (place W) W ∧
        (shape W).2.length = x.1.t.length + x.1.t'.length + 2 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hX x hx
    obtain ⟨⟨t₁,t₂⟩,f₁,f₂⟩ := choice_mem hr₀ (hE _ h₁).2.1 h₂
    have ok : (P x).ok := by
      refine ⟨f₁,f₂,?_⟩
      rw [ZMod.card]
      change x.2.2 + (L*x.2.1.count-1-x.2.2) + 1 = L*x.2.1.count
      omega
    obtain ⟨⟨U,f,V'⟩,hq,rfl⟩ := mem_image.1 hW
    obtain ⟨hU,hq⟩ := mem_product.1 hq
    obtain ⟨hf,hV₁⟩ := mem_product.1 hq
    obtain ⟨hf₁,hf₂⟩ := mem_filter.1 hf
    have sU := (mem_shapeWords _ _ _).1 hU
    have sV := (mem_shapeWords _ _ _).1 hV₁
    have hmk' := hmk x.1 h₁ U.length _
      ⟨P x,U,V',f,⟨rfl,t₁,rfl,rfl,t₂⟩,ok,rfl,sU,sV,rfl,hf₁,hf₂⟩
    refine ⟨hmk'.1,ok,⟨U,V',f,hmk'.2.symm,sU,sV,rfl⟩,?_⟩
    have := (moved_shape (placed_sub _ _ _ _ _ _ _ _ _ _ _ hW)).2
    rw [this,← t₁,← t₂]
    simp [newRuns,oldRuns]
  have inj : Set.InjOn P (X : Set _) := by
    intro x hx y hy hxy
    obtain ⟨h₁,h₂,_,_⟩ := hX x hx
    obtain ⟨h₃,h₄,_,_⟩ := hX y hy
    obtain ⟨⟨t₁,t₂⟩,_⟩ := choice_mem hr₀ (hE _ h₁).2.1 h₂
    obtain ⟨⟨t₃,t₄⟩,_⟩ := choice_mem hr₀ (hE _ h₃).2.1 h₄
    obtain ⟨m,⟨⟨k,D⟩,⟨k',D'⟩⟩,l⟩ := x
    obtain ⟨m',⟨⟨j,B⟩,⟨j',B'⟩⟩,l'⟩ := y
    simp only [P,Mark.plan,Plan.mk.injEq] at hxy
    obtain ⟨u₁,rfl,rfl,u₂,u₃,rfl,rfl,rfl,_⟩ := hxy
    have hm : m = m' := by
      refine hinj h₁ h₃ ?_
      unfold Mark.whole
      dsimp only at t₁ t₂ t₃ t₄
      rw [u₁,u₂,u₃,← t₁,← t₂,← t₃,← t₄]
    subst hm
    rfl
  -- the weights behind one new word
  have behind (W : List (Label L)) :
      ∑ x ∈ X.filter fun x => W ∈ Z x, (P x).weight a ≤ Real.exp 4 := by
    rcases (X.filter fun x => W ∈ Z x).eq_empty_or_nonempty with he|⟨x₀,hx₀⟩
    · rw [he,sum_empty]
      exact (Real.exp_pos _).le
    have hin : Set.InjOn P ((X.filter fun x => W ∈ Z x : Finset _) : Set _) :=
      inj.mono fun x hx => (mem_filter.1 hx).1
    rw [← sum_image (f:=fun q : Plan (ZMod L) => q.weight a) hin]
    refine (old_shapes ha.le (by linarith) o (place W) W _ fun q hq => ?_).trans ?_
    · obtain ⟨x,hx,rfl⟩ := mem_image.1 hq
      obtain ⟨h₁,h₂⟩ := mem_filter.1 hx
      exact ⟨(made x h₁ W h₂).2.1,(made x h₁ W h₂).2.2.1⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.1 hx₀
    rw [(made x₀ h₁ W h₂).2.2.2]
    have hlen := (hE _ (hX _ h₁).1).2.1.2.2
    simp only [Mark.whole,List.length_append,List.length_cons,ZMod.card] at hlen
    push_cast at hlen
    have hb : 1/(1-a) ≤ Real.exp (2*a) := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left (exp_two ha.le (by linarith)) (Real.exp_pos (2*a)).le
      rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at this
    have hp : 0 < 1-a := by linarith
    refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have h₅ : a*(Λ*L) ≤ 1 := by
      refine le_trans ?_ hc₁
      have : Λ*L*1 ≤ Λ*L*L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have h₆ : ((x₀.1.t.length:ℝ) + x₀.1.t'.length + 2) ≤ 2*(Λ*L) := by linarith
    calc _ ≤ 2*(Λ*L)*(2*a) := mul_le_mul_of_nonneg_right h₆ (by positivity)
      _ = 4*(a*(Λ*L)) := by ring
      _ ≤ 4 := by linarith
  have hwt (m : Mark (ZMod L)) (c : Choice (ZMod L)) (x y : ℕ) :
      0 ≤ (m.plan c x y).weight a := by
    have h₁ (D : Cuts (ZMod L)) : 0 ≤ cutsWeight a D := List.prod_nonneg fun x hx => by
      obtain ⟨q,_,rfl⟩ := List.mem_map.1 hx
      exact cutWeight_nonneg ha.le (by linarith) _ _
    have h₂ (M k : ℕ) := cutWeight_nonneg ha.le (show a < 1 by linarith) M k
    exact mul_nonneg (mul_nonneg (h₂ _ _) (h₁ _)) (mul_nonneg (h₂ _ _) (h₁ _))
  have hsm (m : Mark (ZMod L)) : 0 ≤ shapeMass α h m.whole :=
    mul_nonneg (flat_nonneg _ _) (Nat.cast_nonneg _)
  -- one old shape
  have one (m) (hm : m ∈ E) : (α:ℝ)*K₀*shapeMass α h m.whole ≤
      C₁*(L:ℝ)^3*∑ c ∈ G m, ∑ l ∈ range (L*c.count),
        (m.plan c l (L*c.count-1-l)).weight a * ∑ W ∈ Z ⟨m,c,l⟩, wordMass α h W := by
    obtain ⟨hz,hreg,hlong⟩ := hE m hm
    have h₁ := mark_mean m ha ha' hr' hΛ (by rw [ZMod.card]; exact hc₁)
      (by rw [ZMod.card]; exact hc₂) hreg hlong hV'
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg α.2.1 (hsm m))
    rw [mul_sum] at h₂
    rw [mul_sum]
    refine le_trans (le_of_eq (by rw [hK₀]; ring)) (h₂.trans (sum_le_sum fun c hc => ?_))
    obtain ⟨hc₃,hc₄⟩ := mem_filter.1 hc
    obtain ⟨⟨t₁,t₂⟩,f₁,f₂⟩ := choice_mem hr₀ hreg hc₃
    have hpos : 0 < c.count := by
      have : (0:ℝ) < c.count := hK₀p.trans_le hc₄
      exact_mod_cast this
    have h₃ := move_places (α:=α) (h:=h) (C:=C₁) m.n m.n' c.1.1 c.2.1 c.1.2 c.2.2 m.i o m.z w
      c.count f₁ f₂ rfl hpos (hS L o m.z c.count w hz
        ((hK _ (by linarith) hV).trans hc₄) (by
          have := (hK (w^2*Real.log (2*L)) (by positivity)
            (by rw [← mul_assoc]; exact hw)).trans hc₄
          rwa [← mul_assoc] at this))
    rw [t₁,t₂] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₃ (hwt m c 0 0)
    refine le_trans (le_of_eq ?_) (h₄.trans (le_of_eq ?_))
    · unfold Mark.cost Mark.whole
      ring
    · rw [mul_left_comm,mul_sum]
      rfl
  have total : (α:ℝ)*K₀*∑ m ∈ E, shapeMass α h m.whole ≤
      C₁*(L:ℝ)^3*(Real.exp 4*∑ W ∈ S, wordMass α h W) := by
    rw [mul_sum]
    refine (sum_le_sum one).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : ∑ m ∈ E, ∑ c ∈ G m, ∑ l ∈ range (L*c.count),
        (m.plan c l (L*c.count-1-l)).weight a * ∑ W ∈ Z ⟨m,c,l⟩, wordMass α h W =
          ∑ x ∈ X, (P x).weight a * ∑ W ∈ Z x, wordMass α h W := by
      unfold X
      rw [sum_sigma]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_sigma]
    rw [e]
    have e' : ∑ x ∈ X, (P x).weight a * ∑ W ∈ Z x, wordMass α h W =
        ∑ W ∈ S, (∑ x ∈ X.filter fun x => W ∈ Z x, (P x).weight a) * wordMass α h W := by
      have h₁ (x) (hx : x ∈ X) : (P x).weight a * ∑ W ∈ Z x, wordMass α h W =
          ∑ W ∈ S, if W ∈ Z x then (P x).weight a * wordMass α h W else 0 := by
        rw [← sum_filter,mul_sum]
        refine sum_congr ?_ fun _ _ => rfl
        ext W
        exact ⟨fun hW => mem_filter.2 ⟨(made x hx W hW).1,hW⟩,fun hW => (mem_filter.1 hW).2⟩
      rw [sum_congr rfl h₁,sum_comm]
      refine sum_congr rfl fun W _ => ?_
      rw [sum_mul,sum_filter]
    rw [e',mul_sum]
    exact sum_le_sum fun W _ => mul_le_mul_of_nonneg_right (behind W) (hmass W)
  have eK : a*V = 8*e₀*K₀ := by
    rw [hK₀,Real.exp_neg]
    change _ = 8*e₀*(e₀⁻¹*(a*V)/8)
    field_simp
  have hT : 0 ≤ ∑ W ∈ S, wordMass α h W := sum_nonneg fun W _ => hmass W
  calc _ = 8*e₀*((α:ℝ)*K₀*∑ m ∈ E, shapeMass α h m.whole) := by rw [eK]; ring
    _ ≤ 8*e₀*(C₁*(L:ℝ)^3*(Real.exp 4*∑ W ∈ S, wordMass α h W)) :=
        mul_le_mul_of_nonneg_left total (by positivity)
    _ = (C-264)*((L:ℝ)^3*∑ W ∈ S, wordMass α h W) := by rw [hC]; ring
    _ ≤ C*((L:ℝ)^3*∑ W ∈ S, wordMass α h W) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Mix
