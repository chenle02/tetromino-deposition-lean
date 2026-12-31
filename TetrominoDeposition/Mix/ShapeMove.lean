/-
Le Chen. The mass of the words made by the slab move, against the mass of the old shape.
Layers of stays are deleted from the runs, the slab comes after a chosen sticky launch, and
one of its stays is replaced by a sticky launch at the vacancy o. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.ShapeLaw
public import TetrominoDeposition.Mix.SlabJoin

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

section Cards

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean count of a run. -/
def runMean (n : ι → ℕ) : ℝ := ((∑ i, n i : ℕ) : ℝ) / Fintype.card ι

/-- k layers may be deleted from the run: none, or few from a run with nearly equal counts. -/
def Fit (n : ι → ℕ) (k : ℕ) : Prop :=
  k = 0 ∨ (0 < runMean n ∧ (∀ i, 3/4*runMean n ≤ n i) ∧ (k:ℝ) ≤ runMean n/4)

def runCost (n : ι → ℕ) (k : ℕ) : ℝ := 4*k*runSpread n (runMean n)/(runMean n)^2

omit [DecidableEq ι] in
lemma Fit.le [Nonempty ι] {n : ι → ℕ} {k : ℕ} (h : Fit n k) (i : ι) : k ≤ n i := by
  rcases h with rfl|⟨h₀,h₁,h₂⟩
  · exact Nat.zero_le _
  · have : (k:ℝ) ≤ n i := by linarith [h₁ i]
    exact_mod_cast this

omit [DecidableEq ι] in
lemma Fit.total [Nonempty ι] {n : ι → ℕ} {k : ℕ} (h : Fit n k) :
    ∑ i, n i = ∑ i, (n i - k) + Fintype.card ι * k := by
  have : ∑ i, n i = ∑ i, ((n i - k) + k) := sum_congr rfl fun i _ => by have := h.le i; omega
  rw [this,sum_add_distrib]
  simp

lemma run_layers [Nonempty ι] {n : ι → ℕ} {k : ℕ} (h : Fit n k) :
    Real.exp (-runCost n k) * arrange (∑ i, n i) n ≤
      (Fintype.card ι:ℝ)^(Fintype.card ι*k) *
        arrange (∑ i, (n i - k)) (fun i => n i - k) := by
  have ht := h.total
  rcases h with rfl|⟨h₀,h₁,h₂⟩
  · simp [runCost]
  · have hc : (Fintype.card ι:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have := layer_count n rfl h₀ (by rw [runMean]; field_simp) h₁ h₂
    rwa [show ∑ i, n i - Fintype.card ι*k = ∑ i, (n i - k) by omega] at this

/-- Later runs: the sticky launch before the run, its counts, and the number of deleted layers. -/
abbrev Cuts (ι : Type*) := List (ι × (ι → ℕ) × ℕ)

omit [Fintype ι] [DecidableEq ι] in
def oldRuns (D : Cuts ι) : List (ι × (ι → ℕ)) := D.map fun p => (p.1,p.2.1)

omit [Fintype ι] [DecidableEq ι] in
def newRuns (D : Cuts ι) : List (ι × (ι → ℕ)) := D.map fun p => (p.1,fun i => p.2.1 i - p.2.2)

omit [Fintype ι] [DecidableEq ι] in
def lost (k : ℕ) (D : Cuts ι) : ℕ := k + (D.map fun p => p.2.2).sum

def costs (n : ι → ℕ) (k : ℕ) (D : Cuts ι) : ℝ :=
  runCost n k + (D.map fun p => runCost p.2.1 p.2.2).sum

def Fits (n : ι → ℕ) (k : ℕ) (D : Cuts ι) : Prop := Fit n k ∧ ∀ p ∈ D, Fit p.2.1 p.2.2

lemma shape_cost [Nonempty ι] (n : ι → ℕ) (k : ℕ) (D : Cuts ι) (h : Fits n k D) :
    Real.exp (-costs n k D) * shapeCard n (oldRuns D) ≤
      (Fintype.card ι:ℝ)^(Fintype.card ι*lost k D) *
        shapeCard (fun i => n i - k) (newRuns D) := by
  induction D generalizing n k with
  | nil => simpa [costs,lost,oldRuns,newRuns,shapeCard] using run_layers h.1
  | cons p D ih =>
    have h₁ := run_layers h.1
    have h₂ := ih p.2.1 p.2.2 ⟨h.2 p List.mem_cons_self,fun q hq =>
      h.2 q (List.mem_cons_of_mem _ hq)⟩
    have e₁ : costs n k (p :: D) = runCost n k + costs p.2.1 p.2.2 D := by simp [costs]
    have e₂ : lost k (p :: D) = k + lost p.2.2 D := by simp [lost]
    have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    rw [e₁,e₂,neg_add,Real.exp_add,Nat.mul_add,pow_add]
    simp only [oldRuns,newRuns,List.map_cons,shapeCard,Nat.cast_mul] at hh ⊢
    refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_)) <;> ring

omit [DecidableEq ι] in
lemma stays_lost [Nonempty ι] (n : ι → ℕ) (k : ℕ) (D : Cuts ι) (h : Fits n k D) :
    stayCount n (oldRuns D) =
      stayCount (fun i => n i - k) (newRuns D) + Fintype.card ι * lost k D := by
  induction D generalizing n k with
  | nil => simpa [stayCount,oldRuns,newRuns,lost] using h.1.total
  | cons p D ih =>
    have h₁ := h.1.total
    have h₂ := ih p.2.1 p.2.2 ⟨h.2 p List.mem_cons_self,fun q hq =>
      h.2 q (List.mem_cons_of_mem _ hq)⟩
    simp only [stayCount,oldRuns,newRuns,lost,List.map_cons,List.sum_cons,Nat.mul_add] at h₂ ⊢
    omega

lemma shapeCard_append (n n' : ι → ℕ) (i : ι) (t t' : List (ι × (ι → ℕ))) :
    shapeCard n (t ++ (i,n') :: t') = shapeCard n t * shapeCard n' t' := by
  induction t generalizing n with
  | nil => rfl
  | cons p t ih => simp only [List.cons_append,shapeCard,ih,mul_assoc]

omit [DecidableEq ι] in
lemma stayCount_append (n n' : ι → ℕ) (i : ι) (t t' : List (ι × (ι → ℕ))) :
    stayCount n (t ++ (i,n') :: t') = stayCount n t + stayCount n' t' := by
  simp [stayCount,add_assoc]

omit [Fintype ι] in
lemma shape_append (U X : List (ι × Bool)) (i : ι) :
    shape (U ++ (i,true) :: X) =
      ((shape U).1,(shape U).2 ++ (i,(shape X).1) :: (shape X).2) := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    rcases a with ⟨j,_|_⟩ <;> simp [shape,ih]

/-- The slab as a list, with the sticky launch at o after a letters. -/
def slabList (a b : ℕ) (o : ι) (f : Fin (a+b) → ι) : List (ι × Bool) :=
  stays (fun k => f (Fin.castAdd b k)) ++ (o,true) :: stays fun k => f (Fin.natAdd a k)

omit [Fintype ι] [DecidableEq ι] in
lemma slabList_length (a b : ℕ) (o : ι) (f : Fin (a+b) → ι) :
    (slabList a b o f).length = a+b+1 := by
  simp [slabList,stays]
  omega

omit [Fintype ι] [DecidableEq ι] in
lemma slabList_inj (a b : ℕ) (o : ι) : Function.Injective (slabList a b o) := by
  intro f g h
  obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp [stays])
  have e₁ := stays_inj h₁
  have e₂ := stays_inj (List.cons.inj h₂).2
  funext k
  refine Fin.addCases (fun k => congrFun e₁ k) (fun k => congrFun e₂ k) k

/-- The new words. The runs before and after the sticky launch at i have the shapes (n,t) and
(n',t'), and the slab f comes between. -/
def movedWords (n n' : ι → ℕ) (i o z : ι) (t t' : List (ι × (ι → ℕ))) (a b w : ℕ) :
    Finset (List (ι × Bool)) :=
  (shapeWords n t ×ˢ slabWords a b w o z ×ˢ shapeWords n' t').image fun q =>
    q.1 ++ (i,true) :: (slabList a b o q.2.1 ++ q.2.2)

lemma moved_card (n n' : ι → ℕ) (i o z : ι) (t t' : List (ι × (ι → ℕ))) (a b w : ℕ) :
    (movedWords n n' i o z t t' a b w).card =
      shapeCard n t * ((slabWords a b w o z).card * shapeCard n' t') := by
  rw [movedWords,card_image_of_injOn,card_product,card_product,shapeWords_card,shapeWords_card]
  rintro ⟨U,f,V⟩ hq ⟨U',f',V'⟩ hq' h
  have h₁ := (mem_shapeWords U n t).1 (mem_product.1 (mem_coe.1 hq)).1
  have h₂ := (mem_shapeWords U' n t).1 (mem_product.1 (mem_coe.1 hq')).1
  obtain ⟨e₁,e₂⟩ := List.append_inj h (by rw [word_size,word_size U',h₁,h₂])
  obtain ⟨e₃,e₄⟩ := List.append_inj (List.cons.inj e₂).2 (by simp only [slabList_length])
  exact Prod.ext e₁ (Prod.ext (slabList_inj a b o e₃) e₄)

/-- The number of stays and of sticky launches is the same for all new words. -/
lemma moved_shape {n n' : ι → ℕ} {i o z : ι} {t t' : List (ι × (ι → ℕ))} {a b w : ℕ}
    {W : List (ι × Bool)} (h : W ∈ movedWords n n' i o z t t' a b w) :
    stayCount (shape W).1 (shape W).2 = stayCount n t + (a + b) + stayCount n' t' ∧
      (shape W).2.length = t.length + t'.length + 2 := by
  obtain ⟨⟨U,f,V⟩,hq,rfl⟩ := mem_image.1 h
  obtain ⟨hU,hq⟩ := mem_product.1 hq
  have h₁ := (mem_shapeWords U n t).1 hU
  have h₂ := (mem_shapeWords V n' t').1 (mem_product.1 hq).2
  have ha := tally_total fun k => f (Fin.castAdd b k)
  have hb := tally_total fun k => f (Fin.natAdd a k)
  have e : shape (slabList a b o f ++ V) =
      (tally fun k => f (Fin.castAdd b k),
        (o,(tally fun k => f (Fin.natAdd a k)) + n') :: t') := by
    rw [slabList,List.append_assoc,List.cons_append,shape_stays]
    simp [shape,shape_stays,h₂]
  constructor
  · rw [shape_append,h₁,e,stayCount_append]
    simp only [stayCount,List.map_cons,List.sum_cons,Pi.add_apply,sum_add_distrib,ha,hb]
    omega
  · rw [shape_append,h₁,e]
    simp only [List.length_append,List.length_cons]
    omega

end Cards

variable {L : ℕ} [NeZero L] {α : unitInterval} {h : Time}

omit [NeZero L] in
/-- One stay is replaced by a sticky launch. -/
lemma flat_step (L : ℕ) (α : unitInterval) (h : Time) (S m : ℕ) :
    (α:ℝ) * flatMass L α h (S+1) m = (1-(α:ℝ)) * flatMass L α h S (m+1) := by
  unfold flatMass
  rw [show S+1+m = S+(m+1) by omega,pow_succ (1-(α:ℝ)),pow_succ (α:ℝ)]
  ring

omit [NeZero L] in
lemma flat_nonneg (S m : ℕ) : 0 ≤ flatMass L α h S m := by
  have := sub_nonneg.2 α.2.2
  have := α.2.1
  unfold flatMass
  positivity

/-- The slab move on masses. The words of the old shape have together at most a bounded multiple
of (1-α)/α times L⁴ of the mass of the new words. The slab has K layers in all, the first part
has M letters for each site and w more. -/
theorem move_mass (n n' : ZMod L → ℕ) (k k' : ℕ) (D D' : Cuts (ZMod L)) (i o z : ZMod L)
    (hz : z ≠ o) (hD : Fits n k D) (hD' : Fits n' k' D') {M s w b : ℕ} (hM : 0 < M)
    (hs : s ≤ 2*M) (hl : 4*M*Real.log (2*(L:ℝ)^2) ≤ (s:ℝ)^2)
    (hb : M*L + w + b + 1 = L*(lost k D + lost k' D')) :
    (α:ℝ) * Real.exp (-(costs n k D + costs n' k' D')) *
        shapeMass α h (n,oldRuns D ++ (i,n') :: oldRuns D') ≤
      (1-(α:ℝ)) * (2*(L:ℝ)^4 * Real.exp (w*((s+w)/M))) *
        ∑ W ∈ movedWords (fun j => n j - k) (fun j => n' j - k') i o z (newRuns D) (newRuns D')
          (M*L+w) b w, wordMass α h W := by
  have h₁ := shape_cost n k D hD
  have h₂ := shape_cost n' k' D' hD'
  have h₃ := slab_share (ι:=ZMod L) hz hM hs (by rwa [ZMod.card]) w b
  have e₁ := stays_lost n k D hD
  have e₂ := stays_lost n' k' D' hD'
  rw [ZMod.card] at h₁ h₂ h₃ e₁ e₂
  set c₁ := shapeCard n (oldRuns D)
  set c₂ := shapeCard n' (oldRuns D')
  set d₁ := shapeCard (fun j => n j - k) (newRuns D)
  set d₂ := shapeCard (fun j => n' j - k') (newRuns D')
  set A := (slabWords (M*L+w) b w o z).card
  set S := stayCount (fun j => n j - k) (newRuns D) + (M*L+w+b) +
    stayCount (fun j => n' j - k') (newRuns D') with hS
  set m := D.length + D'.length + 1 with hm
  have new : ∑ W ∈ movedWords (fun j => n j - k) (fun j => n' j - k') i o z (newRuns D)
      (newRuns D') (M*L+w) b w, wordMass α h W = (d₁ * (A * d₂) : ℕ) * flatMass L α h S (m+1) := by
    rw [sum_congr rfl fun W hW => ?_,sum_const,moved_card,nsmul_eq_mul]
    obtain ⟨h₄,h₅⟩ := moved_shape hW
    rw [mass_shape,h₄,h₅]
    simp only [newRuns,List.length_map]
    rfl
  have old : shapeMass α h (n,oldRuns D ++ (i,n') :: oldRuns D') =
      flatMass L α h (S+1) m * (c₁ * c₂ : ℕ) := by
    have h₄ : stayCount n (oldRuns D ++ (i,n') :: oldRuns D') = S+1 := by
      rw [stayCount_append,e₁,e₂]
      have := Nat.mul_add L (lost k D) (lost k' D')
      omega
    have h₅ : (oldRuns D ++ (i,n') :: oldRuns D').length = m := by
      simp [oldRuns,hm]
      omega
    simp only [shapeMass,h₄,h₅,shapeCard_append]
    rfl
  have card : Real.exp (-(costs n k D + costs n' k' D')) * (c₁*c₂) ≤
      2*(L:ℝ)^4 * Real.exp (w*((s+w)/M)) * (d₁ * (A * d₂)) := by
    have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    have e : (L:ℝ)^(L*lost k D) * (L:ℝ)^(L*lost k' D') = (L:ℝ)^(M*L+w+b) * L := by
      rw [← pow_add,← pow_succ,hb,Nat.mul_add]
    calc _ = Real.exp (-costs n k D) * c₁ * (Real.exp (-costs n' k' D') * c₂) := by
          rw [neg_add,Real.exp_add]
          ring
      _ ≤ _ := hh
      _ = (L:ℝ)^(M*L+w+b) * (L * (d₁ * d₂)) := by
          rw [← mul_assoc ((L:ℝ)^(M*L+w+b)),← e]
          ring
      _ ≤ (2*(L:ℝ)^3 * Real.exp (w*((s+w)/M)) * A) * (L * (d₁ * d₂)) :=
          mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = _ := by ring
  rw [new,old]
  calc _ = ((α:ℝ) * flatMass L α h (S+1) m) *
        (Real.exp (-(costs n k D + costs n' k' D')) * (c₁*c₂)) := by push_cast; ring
    _ = ((1-(α:ℝ)) * flatMass L α h S (m+1)) *
        (Real.exp (-(costs n k D + costs n' k' D')) * (c₁*c₂)) := by rw [flat_step]
    _ ≤ ((1-(α:ℝ)) * flatMass L α h S (m+1)) *
        (2*(L:ℝ)^4 * Real.exp (w*((s+w)/M)) * (d₁ * (A * d₂))) :=
        mul_le_mul_of_nonneg_left card (mul_nonneg (sub_nonneg.2 α.2.2) (flat_nonneg _ _))
    _ = _ := by push_cast; ring

end TetrominoDeposition.Mix
