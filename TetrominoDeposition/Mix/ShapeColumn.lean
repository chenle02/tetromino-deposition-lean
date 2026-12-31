/-
Le Chen. How many old shapes give one new word. Each run of N stays loses k layers with the
binomial weight of N/L trials. For one new word and one place of the crossing, the weights of
all old shapes and all choices of layers add up to at most (1-p)^(-R), with R the number of
sticky launches. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.ShapeMove

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {p : ℝ}

/-- The weight of k deleted layers when v layers remain. -/
def layerWeight (p : ℝ) (v k : ℕ) : ℝ := ((v+k).choose k : ℝ) * p^k * (1-p)^v

lemma layerWeight_nonneg (h : 0 ≤ p) (h' : p < 1) (v k : ℕ) : 0 ≤ layerWeight p v k := by
  have : 0 ≤ 1-p := by linarith
  unfold layerWeight
  positivity

def listWeight (p : ℝ) : List ℕ → List ℕ → ℝ
  | [],_ => 1
  | _ :: _,[] => 0
  | v :: vs,k :: ks => layerWeight p v k * listWeight p vs ks

lemma listWeight_nonneg (h : 0 ≤ p) (h' : p < 1) (vs ks : List ℕ) : 0 ≤ listWeight p vs ks := by
  induction vs generalizing ks with
  | nil => exact zero_le_one
  | cons v vs ih =>
    cases ks with
    | nil => exact le_rfl
    | cons k ks => exact mul_nonneg (layerWeight_nonneg h h' v k) (ih ks)

/-- The sum over the deleted layers of a list of runs. -/
lemma list_column (h : 0 ≤ p) (h' : p < 1) (vs : List ℕ) (Q : Finset (List ℕ))
    (hQ : ∀ q ∈ Q, q.length = vs.length) :
    ∑ q ∈ Q, listWeight p vs q ≤ (1/(1-p))^vs.length := by
  have hp : 0 < 1-p := by linarith
  induction vs generalizing Q with
  | nil =>
    have : Q ⊆ {[]} := fun q hq => mem_singleton.2 (List.eq_nil_of_length_eq_zero (hQ q hq))
    refine (sum_le_sum_of_subset_of_nonneg this fun _ _ _ => zero_le_one).trans ?_
    simp
  | cons v vs ih =>
    let A := Q.image List.headI
    let B := Q.image List.tail
    have sub : Q ⊆ (A ×ˢ B).image fun x => x.1 :: x.2 := by
      intro q hq
      cases q with
      | nil => simpa using hQ _ hq
      | cons k ks => exact mem_image.2 ⟨(k,ks),mem_product.2
          ⟨mem_image.2 ⟨_,hq,rfl⟩,mem_image.2 ⟨_,hq,rfl⟩⟩,rfl⟩
    have hB : ∀ q ∈ B, q.length = vs.length := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := mem_image.1 hq
      simp [hQ r hr]
    calc _ ≤ ∑ q ∈ (A ×ˢ B).image fun x => x.1 :: x.2, listWeight p (v :: vs) q :=
          sum_le_sum_of_subset_of_nonneg sub fun q _ _ => listWeight_nonneg h h' _ q
      _ = ∑ k ∈ A, ∑ ks ∈ B, layerWeight p v k * listWeight p vs ks := by
          rw [sum_image,sum_product]
          · rfl
          · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ hh
            exact Prod.ext (List.cons.inj hh).1 (List.cons.inj hh).2
      _ = (∑ k ∈ A, layerWeight p v k) * ∑ ks ∈ B, listWeight p vs ks := (sum_mul_sum _ _ _ _).symm
      _ ≤ (1/(1-p)) * (1/(1-p))^vs.length :=
          mul_le_mul (layer_column h h' v A) (ih B hB)
            (sum_nonneg fun q _ => listWeight_nonneg h h' _ q) (by positivity)
      _ = _ := by rw [List.length_cons,pow_succ,mul_comm]

/-- The binomial weight of k successes in M trials. -/
def cutWeight (p : ℝ) (M k : ℕ) : ℝ := (M.choose k : ℝ) * p^k * (1-p)^(M-k)

lemma cutWeight_nonneg (h : 0 ≤ p) (h' : p < 1) (M k : ℕ) : 0 ≤ cutWeight p M k := by
  have : 0 ≤ 1-p := by linarith
  unfold cutWeight
  positivity

lemma cut_column (h : 0 ≤ p) (h' : p < 1) (M : ℕ) (Q : Finset ℕ) :
    ∑ k ∈ Q, cutWeight p M k ≤ 1 := by
  have e : ∑ k ∈ range (M+1), cutWeight p M k = 1 := by
    have := add_pow p (1-p) M
    rw [add_sub_cancel,one_pow] at this
    rw [this]
    exact sum_congr rfl fun k _ => by unfold cutWeight; ring
  rw [← e]
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=range (M+1)))
    fun k _ _ => cutWeight_nonneg h h' M k).trans_eq ?_
  refine (sum_subset subset_union_right fun k _ hk => ?_).symm
  have : M < k := by
    have := mt mem_range.2 hk
    omega
  simp [cutWeight,Nat.choose_eq_zero_of_lt this]

section TwoPieces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
def cuts (D : Cuts ι) : List ℕ := D.map fun q => q.2.2

/-- An old shape cut at the crossing, with the deleted layers and the place of the new launch. -/
structure Plan (ι : Type*) where
  n : ι → ℕ
  k : ℕ
  D : Cuts ι
  i : ι
  n' : ι → ℕ
  k' : ℕ
  D' : Cuts ι
  a : ℕ
  b : ℕ

def Plan.ok (m : Plan ι) : Prop :=
  Fits m.n m.k m.D ∧ Fits m.n' m.k' m.D' ∧
    m.a + m.b + 1 = Fintype.card ι * (lost m.k m.D + lost m.k' m.D')

/-- The plan makes the word W, with the crossing after l letters. -/
def Plan.makes (m : Plan ι) (o : ι) (l : ℕ) (W : List (ι × Bool)) : Prop :=
  ∃ U V, ∃ f : Fin (m.a+m.b) → ι, U.length = l ∧
    shape U = (fun j => m.n j - m.k,newRuns m.D) ∧
    shape V = (fun j => m.n' j - m.k',newRuns m.D') ∧
    W = U ++ (m.i,true) :: (slabList m.a m.b o f ++ V)

def trials (n : ι → ℕ) : ℕ := (∑ i, n i) / Fintype.card ι

def cutsWeight (p : ℝ) (D : Cuts ι) : ℝ := (D.map fun q => cutWeight p (trials q.2.1) q.2.2).prod

def Plan.weight (p : ℝ) (m : Plan ι) : ℝ :=
  cutWeight p (trials m.n) m.k * cutsWeight p m.D *
    (cutWeight p (trials m.n') m.k' * cutsWeight p m.D')

omit [DecidableEq ι] in
lemma fit_weight [Nonempty ι] {n : ι → ℕ} {k : ℕ} (h : Fit n k) :
    cutWeight p (trials n) k = layerWeight p (trials fun i => n i - k) k := by
  have e : trials n = trials (fun i => n i - k) + k := by
    unfold trials
    rw [h.total,Nat.add_mul_div_left _ _ Fintype.card_pos]
  rw [cutWeight,e,Nat.add_sub_cancel]
  rfl

omit [DecidableEq ι] in
lemma cuts_weight [Nonempty ι] (D : Cuts ι) (h : ∀ q ∈ D, Fit q.2.1 q.2.2) :
    cutsWeight p D = listWeight p ((newRuns D).map fun q => trials q.2) (cuts D) := by
  induction D with
  | nil => rfl
  | cons q D ih =>
    have h₁ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    have h₂ := fit_weight (p:=p) (h q List.mem_cons_self)
    unfold cutsWeight at h₁ ⊢
    simp only [List.map_cons,List.prod_cons,newRuns,cuts,listWeight] at h₁ ⊢
    rw [h₁,h₂]

omit [DecidableEq ι] in
lemma cuts_inj [Nonempty ι] {D E : Cuts ι} (hD : ∀ q ∈ D, Fit q.2.1 q.2.2)
    (hE : ∀ q ∈ E, Fit q.2.1 q.2.2) (h : newRuns D = newRuns E) (h' : cuts D = cuts E) :
    D = E := by
  induction D generalizing E with
  | nil =>
    cases E with
    | nil => rfl
    | cons r E => simp [cuts] at h'
  | cons q D ih =>
    cases E with
    | nil => simp [cuts] at h'
    | cons r E =>
      obtain ⟨i,n,k⟩ := q
      obtain ⟨j,m,l⟩ := r
      simp only [newRuns,cuts,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h h'
      obtain ⟨⟨rfl,hn⟩,ht⟩ := h
      obtain ⟨rfl,hk⟩ := h'
      have e : n = m := funext fun x => by
        have h₁ := (hD _ List.mem_cons_self).le x
        have h₂ := (hE _ List.mem_cons_self).le x
        have h₃ := congrFun hn x
        dsimp only at h₁ h₂ h₃
        omega
      rw [e,ih (fun r hr => hD r (List.mem_cons_of_mem _ hr))
        (fun r hr => hE r (List.mem_cons_of_mem _ hr)) ht hk]

omit [Fintype ι] in
lemma shape_slab (a b : ℕ) (o : ι) (f : Fin (a+b) → ι) (V : List (ι × Bool)) :
    shape (slabList a b o f ++ V) = (tally fun k => f (Fin.castAdd b k),
      (o,(tally fun k => f (Fin.natAdd a k)) + (shape V).1) :: (shape V).2) := by
  rw [slabList,List.append_assoc,List.cons_append,shape_stays]
  simp [shape,shape_stays]

/-- Two plans that make the same word at the same place. -/
lemma Plan.agree {m m' : Plan ι} {o : ι} {l : ℕ} {W : List (ι × Bool)}
    (h : m.makes o l W) (h' : m'.makes o l W) :
    m.i = m'.i ∧ (fun j => m.n j - m.k) = (fun j => m'.n j - m'.k) ∧
      newRuns m.D = newRuns m'.D ∧ newRuns m.D' = newRuns m'.D' ∧ m.a = m'.a ∧
      m.b + ∑ j, (m.n' j - m.k') = m'.b + ∑ j, (m'.n' j - m'.k') ∧
      (m.b = m'.b → (fun j => m.n' j - m.k') = fun j => m'.n' j - m'.k') := by
  obtain ⟨U,V,f,hl,hU,hV,rfl⟩ := h
  obtain ⟨U',V',f',hl',hU',hV',hW⟩ := h'
  obtain ⟨rfl,h₁⟩ := List.append_inj hW (hl.trans hl'.symm)
  obtain ⟨hi,hX⟩ := List.cons.inj h₁
  have hs := congrArg shape hX
  rw [shape_slab,shape_slab,hV,hV'] at hs
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj hs
  obtain ⟨h₄,h₅⟩ := List.cons.inj h₃
  have ha : m.a = m'.a := by
    have := congrArg (fun g : ι → ℕ => ∑ i, g i) h₂
    simpa only [tally_total] using this
  have hb := congrArg (fun g : ι → ℕ => ∑ i, g i) (Prod.mk.inj h₄).2
  simp only [Pi.add_apply,sum_add_distrib,tally_total] at hb
  have hn := hU.symm.trans hU'
  refine ⟨(Prod.mk.inj hi).1,(Prod.mk.inj hn).1,(Prod.mk.inj hn).2,h₅,ha,hb,fun e => ?_⟩
  obtain ⟨_,h₆⟩ := List.append_inj hX (by rw [slabList_length,slabList_length,ha,e])
  rw [h₆] at hV
  exact (Prod.mk.inj (hV.symm.trans hV')).1

/-- The weights of all plans that make the word W with the crossing after l letters. -/
theorem old_shapes [Nonempty ι] (h : 0 ≤ p) (h' : p < 1) (o : ι) (l : ℕ) (W : List (ι × Bool))
    (J : Finset (Plan ι)) (hJ : ∀ m ∈ J, m.ok ∧ m.makes o l W) :
    ∑ m ∈ J, m.weight p ≤ (1/(1-p))^(shape W).2.length := by
  have hp : 0 < 1-p := by linarith
  have hone : 1 ≤ 1/(1-p) := (one_le_div hp).2 (by linarith)
  rcases J.eq_empty_or_nonempty with rfl|⟨m₀,hm₀⟩
  · rw [sum_empty]
    positivity
  obtain ⟨ok₀,mk₀⟩ := hJ m₀ hm₀
  let vs := trials (fun j => m₀.n j - m₀.k) :: (newRuns m₀.D).map fun q => trials q.2
  let vs' := (newRuns m₀.D').map fun q => trials q.2
  let T := (m₀.a + 1 + (m₀.b + ∑ j, (m₀.n' j - m₀.k'))) / Fintype.card ι
  let key : Plan ι → (List ℕ × List ℕ) × ℕ := fun m => ((m.k :: cuts m.D,cuts m.D'),m.k')
  let g : (List ℕ × List ℕ) × ℕ → ℝ := fun q =>
    listWeight p vs q.1.1 * listWeight p vs' q.1.2 * cutWeight p (T - (q.1.1.sum + q.1.2.sum)) q.2
  have hg : ∀ q, 0 ≤ g q := fun q => mul_nonneg (mul_nonneg (listWeight_nonneg h h' _ _)
    (listWeight_nonneg h h' _ _)) (cutWeight_nonneg h h' _ _)
  have hw : ∀ m ∈ J, m.weight p = g (key m) := by
    intro m hm
    obtain ⟨⟨h₁,h₂,h₃⟩,mk⟩ := hJ m hm
    obtain ⟨_,e₁,e₂,e₃,e₄,e₅,_⟩ := Plan.agree mk mk₀
    have ht : trials m.n' = T - ((m.k :: cuts m.D).sum + (cuts m.D').sum) := by
      have h₄ := h₂.1.total
      have h₅ : lost m.k m.D + lost m.k' m.D' =
          (m.k :: cuts m.D).sum + (cuts m.D').sum + m.k' := by
        simp only [lost,cuts,List.sum_cons]
        omega
      rw [h₅,Nat.mul_add] at h₃
      have h₆ : m₀.a + 1 + (m₀.b + ∑ j, (m₀.n' j - m₀.k')) = ∑ j, m.n' j +
          Fintype.card ι * ((m.k :: cuts m.D).sum + (cuts m.D').sum) := by omega
      simp only [T,h₆,Nat.add_mul_div_left _ _ (Fintype.card_pos (α:=ι)),Nat.add_sub_cancel]
      rfl
    have e₁' : trials (fun j => m.n j - m.k) = trials fun j => m₀.n j - m₀.k := by rw [e₁]
    unfold Plan.weight
    rw [fit_weight h₁.1,cuts_weight m.D h₁.2,cuts_weight m.D' h₂.2,ht,e₁',e₂,e₃]
    simp only [g,key,vs,vs',listWeight]
    ring
  have hinj : Set.InjOn key J := by
    intro m hm m' hm' hk
    obtain ⟨⟨h₁,h₂,h₃⟩,mk⟩ := hJ m hm
    obtain ⟨⟨h₁',h₂',h₃'⟩,mk'⟩ := hJ m' hm'
    obtain ⟨e₀,e₁,e₂,e₃,e₄,_,e₆⟩ := Plan.agree mk mk'
    simp only [key,Prod.mk.injEq,List.cons.injEq] at hk
    obtain ⟨⟨⟨hk₁,hk₂⟩,hk₃⟩,hk₄⟩ := hk
    have eD := cuts_inj h₁.2 h₁'.2 e₂ hk₂
    have eD' := cuts_inj h₂.2 h₂'.2 e₃ hk₃
    have eb : m.b = m'.b := by
      rw [eD,eD',hk₁,hk₄] at h₃
      omega
    have en : m.n = m'.n := funext fun x => by
      have a₁ := h₁.1.le x
      have a₂ := h₁'.1.le x
      have a₃ := congrFun e₁ x
      omega
    have en' : m.n' = m'.n' := funext fun x => by
      have a₁ := h₂.1.le x
      have a₂ := h₂'.1.le x
      have a₃ := congrFun (e₆ eb) x
      omega
    cases m
    cases m'
    simp_all
  let Q := J.image key
  let A := Q.image fun q => q.1.1
  let B := Q.image fun q => q.1.2
  let C := Q.image fun q => q.2
  have sub : Q ⊆ (A ×ˢ B) ×ˢ C := fun q hq => mem_product.2 ⟨mem_product.2
    ⟨mem_image_of_mem _ hq,mem_image_of_mem _ hq⟩,mem_image_of_mem _ hq⟩
  have len {D E : Cuts ι} (e : newRuns D = newRuns E) : (cuts D).length = (newRuns E).length := by
    rw [← e]
    simp [cuts,newRuns]
  have hA : ∀ q ∈ A, q.length = vs.length := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.1 hq
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hr
    simp [key,vs,len (Plan.agree (hJ m hm).2 mk₀).2.2.1]
  have hB : ∀ q ∈ B, q.length = vs'.length := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := mem_image.1 hq
    obtain ⟨m,hm,rfl⟩ := mem_image.1 hr
    simp [key,vs',len (Plan.agree (hJ m hm).2 mk₀).2.2.2.1]
  have size : vs.length + vs'.length ≤ (shape W).2.length := by
    obtain ⟨U,V,f,_,hU,hV,rfl⟩ := mk₀
    rw [shape_append,shape_slab,hU,hV]
    simp only [vs,vs',List.length_append,List.length_cons,List.length_map]
    omega
  calc _ = ∑ q ∈ Q, g q := by
        rw [sum_congr rfl hw]
        exact (sum_image hinj).symm
    _ ≤ ∑ q ∈ (A ×ˢ B) ×ˢ C, g q := sum_le_sum_of_subset_of_nonneg sub fun q _ _ => hg q
    _ = ∑ x ∈ A ×ˢ B, listWeight p vs x.1 * listWeight p vs' x.2 *
          ∑ k ∈ C, cutWeight p (T - (x.1.sum + x.2.sum)) k := by
        rw [sum_product]
        exact sum_congr rfl fun x _ => by rw [mul_sum]
    _ ≤ ∑ x ∈ A ×ˢ B, listWeight p vs x.1 * listWeight p vs' x.2 :=
        sum_le_sum fun x _ => mul_le_of_le_one_right (mul_nonneg (listWeight_nonneg h h' _ _)
          (listWeight_nonneg h h' _ _)) (cut_column h h' _ _)
    _ = (∑ x ∈ A, listWeight p vs x) * ∑ y ∈ B, listWeight p vs' y := by
        rw [sum_product,sum_mul_sum]
    _ ≤ (1/(1-p))^vs.length * (1/(1-p))^vs'.length :=
        mul_le_mul (list_column h h' vs A hA) (list_column h h' vs' B hB)
          (sum_nonneg fun q _ => listWeight_nonneg h h' _ q) (by positivity)
    _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hone size

end TwoPieces

end TetrominoDeposition.Mix
