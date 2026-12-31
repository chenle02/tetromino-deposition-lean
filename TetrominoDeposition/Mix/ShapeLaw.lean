/-
Le Chen. The law of a box word as a sum over its sticky launches and the counts of the runs of
stays between them. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.RunCount
public import TetrominoDeposition.Cell.SpacingMassClosure
public import TetrominoDeposition.Cell.OneColumnMass

@[expose] public section
noncomputable section

open Finset MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The counts of the first run, then each sticky launch with the counts of the run after it. -/
abbrev Shape (ι : Type*) := (ι → ℕ) × List (ι × (ι → ℕ))

omit [Fintype ι] in
def shape : List (ι × Bool) → Shape ι
  | [] => (0,[])
  | (i,false) :: W => (Pi.single i 1 + (shape W).1,(shape W).2)
  | (i,true) :: W => (0,(i,(shape W).1) :: (shape W).2)

def stays (f : Fin N → ι) : List (ι × Bool) := List.ofFn fun k => (f k,false)

omit [Fintype ι] [DecidableEq ι] in
lemma stays_inj : Function.Injective (stays (ι:=ι) (N:=N)) := fun f g h => by
  funext k
  exact congrArg Prod.fst (congrFun (List.ofFn_injective h) k)

omit [Fintype ι] in
lemma shape_stays (f : Fin N → ι) (V : List (ι × Bool)) :
    shape (stays f ++ V) = (tally f + (shape V).1,(shape V).2) := by
  induction N with
  | zero =>
    have : tally f = 0 := funext fun i => by simp [tally]
    simp [stays,this]
  | succ N ih =>
    have h₁ : stays f = (f 0,false) :: stays (Fin.tail f) := by simp [stays,List.ofFn_succ,Fin.tail]
    have h₂ : tally f = Pi.single (f 0) 1 + tally (Fin.tail f) := by
      funext i
      conv_lhs => rw [← Fin.cons_self_tail f]
      rw [tally_cons,Pi.add_apply,Pi.single_apply,Nat.add_comm]
      simp only [eq_comm]
    rw [h₁,List.cons_append,shape,ih,h₂]
    simp only [add_assoc]

omit [Fintype ι] [DecidableEq ι] in
lemma split_word (W : List (ι × Bool)) :
    (∃ N, ∃ f : Fin N → ι, W = stays f) ∨
      ∃ N, ∃ f : Fin N → ι, ∃ i V, W = stays f ++ (i,true) :: V := by
  induction W with
  | nil => exact .inl ⟨0,Fin.elim0,by simp [stays]⟩
  | cons a W ih =>
    rcases a with ⟨i,_|_⟩
    · have hc {N : ℕ} (f : Fin N → ι) :
          stays (Fin.cons i f : Fin (N+1) → ι) = (i,false) :: stays f := by
        simp [stays,List.ofFn_succ]
      rcases ih with ⟨N,f,rfl⟩|⟨N,f,j,V,rfl⟩
      · exact .inl ⟨N+1,Fin.cons i f,(hc f).symm⟩
      · exact .inr ⟨N+1,Fin.cons i f,j,V,by rw [hc,List.cons_append]⟩
    · exact .inr ⟨0,Fin.elim0,i,W,by simp [stays]⟩

lemma tally_total (f : Fin N → ι) : ∑ i, tally f i = N := by
  have := card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ) fun _ _ => mem_coe.2 (mem_univ _)
  simpa [tally] using this.symm

/-- The runs with counts n. -/
def runWords (n : ι → ℕ) : Finset (List (ι × Bool)) :=
  (univ.filter fun f : Fin (∑ i, n i) → ι => ∀ i, tally f i = n i).image stays

lemma runWords_card (n : ι → ℕ) : (runWords n).card = arrange (∑ i, n i) n :=
  card_image_of_injective _ stays_inj

lemma mem_runWords (f : Fin N → ι) : stays f ∈ runWords (tally f) := by
  have h := tally_total f
  have key : ∀ M, M = N → stays f ∈ (univ.filter fun g : Fin M → ι =>
      ∀ i, tally g i = tally f i).image stays := by
    rintro M rfl
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _,fun _ => rfl⟩)
  exact key _ h

/-- The words with a given shape. -/
def shapeWords (n : ι → ℕ) : List (ι × (ι → ℕ)) → Finset (List (ι × Bool))
  | [] => runWords n
  | (i,n') :: t => (runWords n ×ˢ shapeWords n' t).image fun q => q.1 ++ (i,true) :: q.2

def shapeCard (n : ι → ℕ) : List (ι × (ι → ℕ)) → ℕ
  | [] => arrange (∑ i, n i) n
  | (_,n') :: t => arrange (∑ i, n i) n * shapeCard n' t

lemma of_runWords {n : ι → ℕ} {R : List (ι × Bool)} (h : R ∈ runWords n) :
    R.length = ∑ i, n i ∧ ∀ V, shape (R ++ V) = (n + (shape V).1,(shape V).2) := by
  obtain ⟨f,hf,rfl⟩ := mem_image.1 h
  have ht : tally f = n := funext (mem_filter.1 hf).2
  exact ⟨by simp [stays],fun V => by rw [shape_stays,ht]⟩

theorem mem_shapeWords (W : List (ι × Bool)) (n : ι → ℕ) (t : List (ι × (ι → ℕ))) :
    W ∈ shapeWords n t ↔ shape W = (n,t) := by
  induction t generalizing W n with
  | nil =>
    refine ⟨fun h => ?_,fun h => ?_⟩
    · simpa [shape] using (of_runWords h).2 []
    · rcases split_word W with ⟨N,f,rfl⟩|⟨N,f,i,V,rfl⟩
      · have := shape_stays f []
        rw [List.append_nil,h] at this
        have e : n = tally f := by simpa [shape] using congrArg Prod.fst this
        rw [e]
        exact mem_runWords f
      · rw [shape_stays] at h
        simp [shape] at h
  | cons p t ih =>
    obtain ⟨i,n'⟩ := p
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨⟨R,V⟩,hq,rfl⟩ := mem_image.1 h
      obtain ⟨hR,hV⟩ := mem_product.1 hq
      rw [(of_runWords hR).2]
      simp [shape,(ih V n').1 hV]
    · rcases split_word W with ⟨N,f,rfl⟩|⟨N,f,j,V,rfl⟩
      · have := shape_stays f []
        rw [List.append_nil,h] at this
        simp [shape] at this
      · rw [shape_stays] at h
        simp only [shape,add_zero,Prod.mk.injEq,List.cons.injEq] at h
        obtain ⟨rfl,⟨rfl,h₁⟩,h₂⟩ := h
        exact mem_image.2 ⟨(stays f,V),mem_product.2 ⟨mem_runWords f,
          (ih V n').2 (Prod.ext h₁ h₂)⟩,rfl⟩

lemma shapeWords_card (n : ι → ℕ) (t : List (ι × (ι → ℕ))) :
    (shapeWords n t).card = shapeCard n t := by
  induction t generalizing n with
  | nil => exact runWords_card n
  | cons p t ih =>
    rw [shapeWords,card_image_of_injOn,card_product,runWords_card,ih]
    · rfl
    · rintro ⟨R,V⟩ hq ⟨R',V'⟩ hq' h
      have h₁ := (of_runWords (mem_product.1 (mem_coe.1 hq)).1).1
      have h₂ := (of_runWords (mem_product.1 (mem_coe.1 hq')).1).1
      obtain ⟨e₁,e₂⟩ := List.append_inj h (h₁.trans h₂.symm)
      exact Prod.ext e₁ (List.cons.inj e₂).2

/-- The number of stays of a shape. -/
def stayCount (n : ι → ℕ) (t : List (ι × (ι → ℕ))) : ℕ :=
  ∑ i, n i + (t.map fun p => ∑ i, p.2 i).sum

lemma word_size (W : List (ι × Bool)) :
    W.length = stayCount (shape W).1 (shape W).2 + (shape W).2.length := by
  induction W with
  | nil => simp [shape,stayCount]
  | cons a W ih =>
    rcases a with ⟨i,_|_⟩
    · simp only [shape,stayCount,List.length_cons,Pi.add_apply,sum_add_distrib,sum_pi_single',
        mem_univ,ite_true] at ih ⊢
      omega
    · simp only [shape,stayCount,List.length_cons,List.map_cons,List.sum_cons,Pi.zero_apply,
        sum_const_zero] at ih ⊢
      omega

end Words

variable {L : ℕ} [NeZero L] {α : unitInterval} {h : Time}

/-- The weight of one word with S stays and m sticky launches. -/
def flatMass (L : ℕ) (α : unitInterval) (h : Time) (S m : ℕ) : ℝ :=
  Real.exp (-((L:ℝ)*h)) * (h:ℝ)^(S+m) / (S+m).factorial * ((α:ℝ)^m * (1-(α:ℝ))^S)

lemma marks_shape (α : unitInterval) (W : List (Label L)) :
    (W.map fun z => markWeight α z.2).prod =
      (α:ℝ)^(shape W).2.length * (1-(α:ℝ))^stayCount (shape W).1 (shape W).2 := by
  induction W with
  | nil => simp [shape,stayCount]
  | cons a W ih =>
    rw [List.map_cons,List.prod_cons,ih]
    rcases a with ⟨i,_|_⟩
    · have e : stayCount (Pi.single i 1 + (shape W).1) (shape W).2 =
          stayCount (shape W).1 (shape W).2 + 1 := by
        simp only [stayCount,Pi.add_apply,sum_add_distrib,sum_pi_single',mem_univ,ite_true]
        omega
      simp only [shape,e,markWeight,Bool.false_eq_true,ite_false,pow_succ]
      ring
    · simp only [shape,stayCount,markWeight,ite_true,List.length_cons,List.map_cons,
        List.sum_cons,Pi.zero_apply,sum_const_zero,Nat.zero_add,pow_succ]
      ring

lemma mass_shape (α : unitInterval) (h : Time) (W : List (Label L)) :
    wordMass α h W =
      flatMass L α h (stayCount (shape W).1 (shape W).2) (shape W).2.length := by
  rw [wordMass,flatMass,marks_shape,← word_size]

/-- The mass of all words with a given shape. -/
def shapeMass (α : unitInterval) (h : Time) (σ : Shape (ZMod L)) : ℝ :=
  flatMass L α h (stayCount σ.1 σ.2) σ.2.length * shapeCard σ.1 σ.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {C : Set Ω} {F : Ω → List (Label L)} {c : ℝ}

lemma shape_atom (hc : MeasurableSet C) (hm : ∀ W, MeasurableSet {ω | F ω = W})
    (hl : ∀ W, P.real {ω | ω ∈ C ∧ F ω = W} = c * wordMass α h W) (σ : Shape (ZMod L)) :
    P.real {ω | ω ∈ C ∧ shape (F ω) = σ} = c * shapeMass α h σ := by
  have e : {ω | ω ∈ C ∧ shape (F ω) = σ} =
      ⋃ W ∈ shapeWords σ.1 σ.2, {ω | ω ∈ C ∧ F ω = W} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop,mem_shapeWords]
    exact ⟨fun hh => ⟨_,hh.2,hh.1,rfl⟩,fun ⟨W,h₁,h₂,h₃⟩ => ⟨h₂,h₃ ▸ h₁⟩⟩
  rw [e,measureReal_biUnion_finset]
  · rw [sum_congr rfl fun W hW => (hl W).trans (by
      rw [mass_shape,(mem_shapeWords W σ.1 σ.2).1 hW]),sum_const,shapeWords_card,nsmul_eq_mul]
    unfold shapeMass
    ring
  · intro W _ V _ hWV
    exact Set.disjoint_left.2 fun ω h₁ h₂ => hWV (h₁.2.symm.trans h₂.2)
  · exact fun W _ => hc.inter (hm W)

/-- The law of a box word: a sum over the sticky launches and the counts of the runs. The event C
fixes what happens outside the window and c is its mass there. -/
theorem shape_law (hc : MeasurableSet C) (hm : ∀ W, MeasurableSet {ω | F ω = W})
    (hl : ∀ W, P.real {ω | ω ∈ C ∧ F ω = W} = c * wordMass α h W)
    (E : Set (Shape (ZMod L))) :
    P.real {ω | ω ∈ C ∧ shape (F ω) ∈ E} =
      c * ∑' σ : Shape (ZMod L), E.indicator (shapeMass α h) σ := by
  classical
  have hs (σ : Shape (ZMod L)) : MeasurableSet {ω | shape (F ω) = σ} := by
    have e : {ω | shape (F ω) = σ} = ⋃ W ∈ shapeWords σ.1 σ.2, {ω | F ω = W} := by
      ext ω
      simp [mem_shapeWords]
    rw [e]
    exact Finset.measurableSet_biUnion _ fun W _ => hm W
  have hE : MeasurableSet {ω | ω ∈ C ∧ shape (F ω) ∈ E} := by
    have e : {ω | ω ∈ C ∧ shape (F ω) ∈ E} = C ∩ ⋃ σ ∈ E, {ω | shape (F ω) = σ} := by
      ext ω
      simp
    rw [e]
    exact hc.inter (MeasurableSet.biUnion (Set.to_countable E) fun σ _ => hs σ)
  rw [atom_sum hE hs,← tsum_mul_left]
  refine tsum_congr fun σ => ?_
  by_cases hσ : σ ∈ E
  · rw [Set.indicator_of_mem hσ,← shape_atom hc hm hl σ]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hh.2 ▸ hσ⟩,hh.2⟩⟩
  · rw [Set.indicator_of_notMem hσ,mul_zero]
    have e : {ω | ω ∈ {ω | ω ∈ C ∧ shape (F ω) ∈ E} ∧ shape (F ω) = σ} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      exact fun hh => hσ (hh.2 ▸ hh.1.2)
    rw [e,measureReal_empty]

/-- The law in the window (s,t] with the words in the two other windows fixed. -/
theorem window_shapes {N : Ω → Counts} {B : Ω → Bits} (g : MarkedClocks α P N B) (d : ℤ)
    {s t T : Time} (hst : s ≤ t) (htT : t ≤ T) (U V : List (Label L))
    (E : Set (Shape (ZMod L))) :
    let R := fun a b ω => windowWord d L (N ω) (B ω) a b
    P.real {ω | (R t T ω = U ∧ R 0 s ω = V) ∧ shape (R s t ω) ∈ E} =
      (wordMass α (T-t) U * wordMass α s V) *
        ∑' σ : Shape (ZMod L), E.indicator (shapeMass α (t-s)) σ := by
  intro R
  let : MeasurableSpace (List (Label L)) := ⊤
  let : MeasurableSingletonClass (List (Label L)) := ⟨fun _ => trivial⟩
  obtain ⟨mu,mv,mw,hl⟩ := (windowWords d L s t T hst htT).2 α _ P N B g
  refine shape_law (F:=R s t) ((mu (measurableSet_singleton U)).inter
    (mw (measurableSet_singleton V))) (fun W => mv (measurableSet_singleton W)) (fun W => ?_) E
  refine Eq.trans ?_ ((hl U W V).trans (by ring))
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
  tauto

end TetrominoDeposition.Mix
