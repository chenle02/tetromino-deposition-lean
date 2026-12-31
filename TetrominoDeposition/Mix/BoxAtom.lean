/-
Le Chen. The law of the inner word of a box when the other words and the outer letters are
fixed. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.WindowShared
public import TetrominoDeposition.Mix.BoxWord
public import TetrominoDeposition.Mix.LettersClosure
public import TetrominoDeposition.Cell.WindowWordsClosure
public import TetrominoDeposition.Cell.SpacingMassClosure
public import TetrominoDeposition.Cell.VacantIndex

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- The box label z as a label of the supply [d,d+H). The vacancy keeps the last label. -/
def liftLabel (d m : ℤ) (H K : ℕ) (z : Label (K+1)) : Label H :=
  ((if z.1.val < K then (m+1-d).toNat+z.1.val else H-1 : ℕ),z.2)

lemma decode_lift {d m : ℤ} {H K : ℕ} [NeZero H] (h₁ : d ≤ m+1) (h₂ : m+K+1 < d+H)
    (z : Label (K+1)) : decode d (liftLabel d m H K z) = decode (m+1) z := by
  obtain ⟨z,e⟩ := z
  have hz : z.val < K+1 := ZMod.val_lt z
  have hH : 0 < H := NeZero.pos H
  by_cases h : z.val < K
  · have hv : (((m+1-d).toNat+z.val : ℕ) : ZMod H).val = (m+1-d).toNat+z.val :=
      ZMod.val_natCast_of_lt (by omega)
    simp only [decode,liftLabel,h,ite_true,hv]
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    congr 2
    omega
  · have hv : ((H-1 : ℕ) : ZMod H).val = H-1 := ZMod.val_natCast_of_lt (by omega)
    simp only [decode,liftLabel,h,ite_false,hv]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]

section Words

variable {β γ : Type*} {g : β → Option γ} {q : γ → β}

lemma filter_lift (h : ∀ x a, g x = some a → q a = x) (F : List β) :
    (F.filterMap g).map q = F.filter fun x => (g x).isSome := by
  induction F with
  | nil => rfl
  | cons x F ih =>
    rcases hx : g x with _|a
    · simp [hx,ih]
    · simp [hx,ih,h x a hx]

lemma filter_iff (h : ∀ x a, g x = some a → q a = x) (hq : Function.Injective q) (F : List β)
    (W : List γ) : F.filterMap g = W ↔ (F.filter fun x => (g x).isSome) = W.map q := by
  rw [← filter_lift h]
  exact (List.map_injective_iff.2 hq).eq_iff.symm

end Words

lemma factor_nonneg {L : ℕ} (α : unitInterval) (h : Time) (V : List (Label L)) :
    0 ≤ listFactor α h V := by
  refine mul_nonneg (by positivity) (List.prod_nonneg fun a ha => ?_)
  obtain ⟨z,-,rfl⟩ := List.mem_map.1 ha
  exact mark_nonneg _

lemma factor_map {L M : ℕ} (α : unitInterval) (h : Time) (q : Label L → Label M)
    (hq : ∀ z, (q z).2 = z.2) (V : List (Label L)) :
    listFactor α h (V.map q) = listFactor α h V := by
  simp only [listFactor,marksProduct,List.length_map,List.map_map,Function.comp_def,hq]

/-- **box_atom.** The inner word has the law of a window with K+1 labels, up to one factor. -/
theorem box_atom : BoxAtom.{v} := by
  classical
  intro α Ω _ P _ N B mk d H _ s t T hst htT m K h₁ h₂ U R O X
  have inj := decode_inj (L:=H) d
  have minj : Function.Injective (List.map (decode (L:=H) d)) := List.map_injective_iff.2 inj
  have empty (h : ∀ ω, ¬ (X t T ω = U ∧ X 0 s ω = R ∧ outerPart m K (X s t ω) = O)) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ W : List (Label (K+1)),
        P.real {ω | X t T ω = U ∧ X 0 s ω = R ∧ outerPart m K (X s t ω) = O ∧
          boxPart m K (X s t ω) = W} = c * wordMass α (t-s) W := by
    refine ⟨0,le_rfl,fun W => ?_⟩
    have : {ω | X t T ω = U ∧ X 0 s ω = R ∧ outerPart m K (X s t ω) = O ∧
        boxPart m K (X s t ω) = W} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => h ω ⟨hω.1,hω.2.1,hω.2.2.1⟩
    rw [this,zero_mul,measureReal_empty]
  let p : ZMod H → Bool := fun z => (boxCode m K (decode d (z,true))).isSome
  have hp (z : Label H) : (boxCode m K (decode d z)).isSome = p z.1 := by
    obtain ⟨z,e⟩ := z
    simp only [p,decode,boxCode]
    split_ifs <;> first | rfl | (dsimp only; split_ifs <;> rfl)
  have outer (F : List (Label H)) :
      outerPart m K (F.map (decode d)) = (outsidePart p F).map (decode d) := by
    unfold outerPart outsidePart
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun z _ => ?_
    simp only [Function.comp_apply,← hp z,Option.not_isSome]
  by_cases hU : ∃ U' : List (Label H), U'.map (decode d) = U
  swap
  · exact empty fun ω h => hU ⟨_,h.1⟩
  by_cases hR : ∃ R' : List (Label H), R'.map (decode d) = R
  swap
  · exact empty fun ω h => hR ⟨_,h.2.1⟩
  by_cases hO : ∃ O' : List (Label H), O'.map (decode d) = O ∧ ∀ z ∈ O', p z.1 = false
  swap
  · refine empty fun ω h => hO ⟨_,(outer _).symm.trans h.2.2,fun z hz => ?_⟩
    simpa using (List.mem_filter.1 hz).2
  obtain ⟨U',rfl⟩ := hU
  obtain ⟨R',rfl⟩ := hR
  obtain ⟨O',rfl,hv⟩ := hO
  obtain ⟨m₁,m₂,m₃,law⟩ := (windowWords.{v} d H s t T hst htT).2 α Ω P N B mk
  let F := fun ω => windowWord d H (N ω) (B ω) s t
  let D : Set Ω := {ω | windowWord d H (N ω) (B ω) t T = U' ∧ windowWord d H (N ω) (B ω) 0 s = R'}
  have hD : MeasurableSet D := by
    let _ : MeasurableSpace (List (Label H)) := ⊤
    exact (m₁ (MeasurableSpace.measurableSet_top (s:={U'}))).inter
      (m₃ (MeasurableSpace.measurableSet_top (s:={R'})))
  have hF (w : List (Label H)) : MeasurableSet {ω | F ω = w} := by
    let _ : MeasurableSpace (List (Label H)) := ⊤
    exact m₂ (MeasurableSpace.measurableSet_top (s:={w}))
  have hZ (Z : List (Label H)) : P.real {ω | ω ∈ D ∧ F ω = Z} =
      wordMass α (T-t) U' * wordMass α s R' * wordMass α (t-s) Z := by
    rw [mul_right_comm,← law U' Z R']
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq,D,F]
    tauto
  have inner := inner_law α (t-s) _ p hD hF hv hZ
  have hq (z : Label (K+1)) := decode_lift h₁ h₂ z
  have back (x : Label H) (a : Label (K+1)) (h : boxCode m K (decode d x) = some a) :
      liftLabel d m H K a = x := inj ((hq a).trans (decode_code h))
  have linj : Function.Injective (liftLabel d m H K) := fun a c h => by
    have := congrArg (fun z => boxCode m K (decode d z)) h
    simpa only [hq,code_decode,Option.some.injEq] using this
  have one (F : List (Label H)) (W : List (Label (K+1))) :
      boxPart m K (F.map (decode d)) = W ↔ withinPart p F = W.map (liftLabel d m H K) := by
    unfold boxPart withinPart
    rw [List.filterMap_map,filter_iff (g:=boxCode m K ∘ decode d) (q:=liftLabel d m H K) back linj]
    simp only [Function.comp_apply,hp]
  refine ⟨wordMass α (T-t) U' * wordMass α s R' * Real.exp (-((H:ℝ)*(t-s : Time))) *
    listFactor α (t-s) O' * Real.exp (((K+1:ℕ):ℝ)*(t-s : Time)),?_,fun W => ?_⟩
  · have := word_nonneg (α:=α) (T-t) U'
    have := word_nonneg (α:=α) s R'
    have := factor_nonneg α (t-s) O'
    positivity
  have key := inner (W.map (liftLabel d m H K)) fun z hz => by
    obtain ⟨a,-,rfl⟩ := List.mem_map.1 hz
    rw [← hp,hq,code_decode]
    rfl
  rw [factor_map α (t-s) (liftLabel d m H K) (fun _ => rfl)] at key
  have he : {ω | X t T ω = U'.map (decode d) ∧ X 0 s ω = R'.map (decode d) ∧
      outerPart m K (X s t ω) = O'.map (decode d) ∧ boxPart m K (X s t ω) = W} =
      {ω | (ω ∈ D ∧ outsidePart p (F ω) = O') ∧
        withinPart p (F ω) = W.map (liftLabel d m H K)} := by
    ext ω
    simp only [Set.mem_ofPred_eq,X,sliceWord,outer,one,minj.eq_iff,D,F]
    tauto
  have hw : Real.exp (((K+1:ℕ):ℝ)*(t-s : Time)) * wordMass α (t-s) W = listFactor α (t-s) W := by
    rw [word_factor,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [he,key,mul_assoc _ (Real.exp (((K+1:ℕ):ℝ)*(t-s : Time))),hw]

end TetrominoDeposition.Mix
