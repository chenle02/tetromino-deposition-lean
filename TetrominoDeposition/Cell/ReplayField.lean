/-
Le Chen. Redraw proof, the replay bound on fields: the word of a field split at the bottom and
the top of a box, and two fields that differ only in the box. Book, Chapter 15
(E:fixed-replay).
-/
module

public import TetrominoDeposition.Cell.ReplayWords
public import TetrominoDeposition.Cell.FieldContact

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Classical

variable {n : Counts} {B : Bits} {x x' z : ClockField} {a r s t : Time} {Λ : Finset ℤ}

/-! ### Words -/

lemma listed_filter (P : ℤ → Prop) [DecidablePred P] {J : List SKey} (h : listed z Λ t J) :
    listed z (Λ.filter P) t (J.filter fun w => decide (P w.1.1)) := by
  refine ⟨fun w => ?_,h.2.filter _⟩
  rw [List.mem_filter, h.1, Finset.mem_filter, decide_eq_true_eq]
  tauto

lemma deep_sublist {W₁ W₂ : List Letter} (h : W₁.Sublist W₂) (k : ℕ) (i : ℤ)
    (d : deep k i W₁) : deep k i W₂ := by
  induction k generalizing i W₁ W₂ with
  | zero => trivial
  | succ k ih =>
    obtain ⟨U,w,V,rfl,j,hj,hw,c,hc,d⟩ := d
    obtain ⟨r₁,r₂,rfl,-,h₂⟩ := List.append_sublist_iff.1 h
    obtain ⟨q₁,q₂,rfl,hw',h₃⟩ := List.cons_sublist_iff.1 h₂
    obtain ⟨p₁,p₂,rfl⟩ := List.append_of_mem hw'
    refine ⟨r₁ ++ p₁,w,p₂ ++ q₂,by simp,j,hj,hw,c,hc,?_⟩
    exact ih (h₃.trans (List.sublist_append_right _ _)) _ d

/-- A chain of k launches from i uses only letters within 4k sites of i. -/
lemma deep_filter (k : ℕ) (i : ℤ) (W : List Letter) (d : deep k i W) :
    deep k i (W.filter fun w => decide (|w.1 - i| ≤ 4*(k:ℤ))) := by
  induction k generalizing i W with
  | zero => trivial
  | succ k ih =>
    obtain ⟨U,w,V,rfl,j,hj,hw,c,hc,d⟩ := d
    rw [Finset.mem_Icc] at hj hc
    have hwP : decide (|w.1 - i| ≤ 4*((k+1 : ℕ):ℤ)) = true := by
      rw [decide_eq_true_eq, hw, abs_le]; push_cast; constructor <;> omega
    simp only [List.filter_append, List.filter_cons, hwP, ↓reduceIte]
    refine ⟨_,w,_,rfl,j,Finset.mem_Icc.2 hj,hw,c,Finset.mem_Icc.2 hc,?_⟩
    refine deep_sublist (List.monotone_filter_right _ fun v hv => ?_) _ _ (ih _ V d)
    rw [decide_eq_true_eq, abs_le] at hv ⊢
    push_cast
    constructor <;> omega

/-! ### The word of a field, split at a time -/

/-- The word on (0,t] is the word on (r,t], read from the restarted field,
followed by the word on (0,r]. -/
def splits (z : ClockField) (Λ : Finset ℤ) (r t : Time) : Prop :=
  ∃ V U K, listed z Λ t V ∧ listed (restart (fun _ => r) z) Λ (t-r) U ∧ listed z Λ r K ∧
    sletters V = sletters U ++ sletters K

lemma splits_set (Λ : Finset ℤ) (r t : Time) : MeasurableSet {z : ClockField | splits z Λ r t} := by
  have e : {z : ClockField | splits z Λ r t} = ⋃ V : List SKey, ⋃ U : List SKey,
      ⋃ K : List SKey, ({z | listed z Λ t V} ∩
        restart (fun _ => r) ⁻¹' {z | listed z Λ (t-r) U} ∩ {z | listed z Λ r K}) ∩
          {_z | sletters V = sletters U ++ sletters K} := by
    ext z
    simp only [splits, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun V => MeasurableSet.iUnion fun U => MeasurableSet.iUnion fun K =>
    (((listed_set Λ t V).inter (restart_meas _ (listed_set Λ (t-r) U))).inter
      (listed_set Λ r K)).inter (MeasurableSet.const _)

lemma field_restart (hn : regular n) (B : Bits) (r : Time) {τ : Time} {L : List Key}
    (hL : schedule (elapsed r n) Λ 0 τ L) :
    listed (restart (fun _ => r) (fieldOf n B)) Λ τ
      (L.map (streamKey (elapsed r n) (bitsFrom r n B) τ)) :=
  listed_congr (fun p _ v _ => (field_elapsed hn B r p v).trans rfl)
    (listed_of_schedule (elapsed_regular hn r) (bitsFrom r n B) hL)

lemma field_splits (hn : regular n) (B : Bits) (hrt : r ≤ t) (Λ : Finset ℤ) :
    splits (fieldOf n B) Λ r t := by
  obtain ⟨J,hJ,-⟩ := schedule_exists hn r t Λ
  obtain ⟨K,hK,-⟩ := schedule_exists hn 0 r Λ
  obtain ⟨L',hL',e⟩ := schedule_elapsed hn hrt B hJ
  refine ⟨_,_,_,listed_of_schedule hn B (schedule_join hn hrt hJ hK),field_restart hn B r hL',
    listed_of_schedule hn B hK,?_⟩
  rw [sletters_key, sletters_key, sletters_key, e]
  simp only [letters, List.map_append]

/-- The letters after s of the split word, read from the restarted field. -/
def ftop (z : ClockField) (Λ : Finset ℤ) (s t : Time) : Prop :=
  ∃ (p : List SKey × List SKey) (U : List SKey), fsplit z Λ s t p ∧
    listed (restart (fun _ => s) z) Λ (t-s) U ∧ sletters p.1 = sletters U

lemma ftop_set (Λ : Finset ℤ) (s t : Time) : MeasurableSet {z : ClockField | ftop z Λ s t} := by
  have e : {z : ClockField | ftop z Λ s t} = ⋃ p : List SKey × List SKey, ⋃ U : List SKey,
      ({z | fsplit z Λ s t p} ∩ restart (fun _ => s) ⁻¹' {z | listed z Λ (t-s) U}) ∩
        {_z | sletters p.1 = sletters U} := by
    ext z
    simp only [ftop, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun U =>
    ((fsplit_set Λ s t p).inter (restart_meas _ (listed_set Λ (t-s) U))).inter
      (MeasurableSet.const _)

lemma field_ftop (hn : regular n) (B : Bits) (hst : s ≤ t) (Λ : Finset ℤ) :
    ftop (fieldOf n B) Λ s t := by
  obtain ⟨J,hJ,-⟩ := schedule_exists hn s t Λ
  obtain ⟨K,-,hf⟩ := fsplit_of_schedule hn hst B hJ
  obtain ⟨L',hL',e⟩ := schedule_elapsed hn hst B hJ
  refine ⟨_,_,hf,field_restart hn B s hL',?_⟩
  change sletters (J.map (streamKey n B t)) = _
  rw [sletters_key, sletters_key, e]

/-- Fields with the same increments after s have the same letters after s. -/
lemma ftop_same (h : ftop x Λ s t) (h' : ftop x' Λ s t)
    (hT : restart (fun _ => s) x' = restart (fun _ => s) x)
    {p p' : List SKey × List SKey} (hp : fsplit x Λ s t p) (hp' : fsplit x' Λ s t p') :
    sletters p'.1 = sletters p.1 := by
  obtain ⟨q,U,hq,hU,e⟩ := h
  obtain ⟨q',U',hq',hU',e'⟩ := h'
  rw [hT] at hU'
  rw [hp'.unique hq', hp.unique hq, e, e', hU'.unique hU]

/-! ### Two fields that differ in a box -/

/-- The word on (0,t] in three parts: after r, on (a,r] and up to a. -/
def parts (z : ClockField) (Λ : Finset ℤ) (a r t : Time) (V U M K : List SKey) : Prop :=
  listed z Λ t V ∧ listed (restart (fun _ => r) z) Λ (t-r) U ∧
    listed (restart (fun _ => a) z) Λ (r-a) M ∧ listed z Λ a K ∧
    sletters V = sletters U ++ (sletters M ++ sletters K)

lemma parts_of_splits (h₁ : splits z Λ r t) (h₂ : splits z Λ a r) :
    ∃ V U M K, parts z Λ a r t V U M K := by
  obtain ⟨V,U,K₁,hV,hU,hK₁,e₁⟩ := h₁
  obtain ⟨K₂,M,K,hK₂,hM,hK,e₂⟩ := h₂
  refine ⟨V,U,M,K,hV,hU,hM,hK,?_⟩
  rw [e₁, hK₁.unique hK₂, e₂]

/-- Mark the letters at the sites of S. -/
def markIn (S : Set ℤ) (M : List SKey) : List (Letter × Bool) :=
  M.map fun w => (w.1,decide (w.1.1 ∈ S))

lemma all_markIn (S : Set ℤ) (M : List SKey) : allOf (markIn S M) = sletters M := by
  simp only [allOf, markIn, sletters, List.map_map]
  rfl

lemma kept_markIn (S : Set ℤ) (M : List SKey) :
    keptOf (markIn S M) = sletters (M.filter fun w => decide (w.1.1 ∉ S)) := by
  simp only [keptOf, markIn, sletters, List.filter_map, List.map_map]
  rfl

/-- Two fields with the same launches outside the sites S and the times (a,r].
If the heights at time a are at least m₀ on S, and at time r at most m on S
for both, then the heights at any later time differ by at most m - m₀. -/
theorem compare_fields (S : Set ℤ)
    (hT : restart (fun _ => r) x' = restart (fun _ => r) x)
    (hB : ∀ p : Tag, ∀ τ ≤ a, x' p τ = x p τ)
    (hO : ∀ p : Tag, p.1 ∉ S → ∀ τ, restart (fun _ => a) x' p τ = restart (fun _ => a) x p τ)
    {V U M K V' U' M' K' : List SKey} (h : parts x Λ a r t V U M K)
    (h' : parts x' Λ a r t V' U' M' K') {m m₀ : ℝ}
    (h0 : ∀ i ∈ S, m₀ ≤ (sletters K).foldr readRow flat i)
    (hm : ∀ i ∈ S, (sletters M).foldr readRow ((sletters K).foldr readRow flat) i ≤ m)
    (hm' : ∀ i ∈ S, (sletters M').foldr readRow ((sletters K).foldr readRow flat) i ≤ m)
    (i : ℤ) :
    |(sletters V).foldr readRow flat i - (sletters V').foldr readRow flat i| ≤
      max (m - m₀) 0 := by
  obtain ⟨-,hU,hM,hK,e⟩ := h
  obtain ⟨-,hU',hM',hK',e'⟩ := h'
  rw [hT] at hU'
  have eU : U' = U := hU'.unique hU
  have eK : K' = K := (listed_congr (fun p _ τ hτ => hB p τ hτ) hK').unique hK
  have eM : (M'.filter fun w => decide (w.1.1 ∉ S)) = M.filter fun w => decide (w.1.1 ∉ S) :=
    (listed_congr (fun p hp τ _ => hO p (Finset.mem_filter.1 hp).2 τ)
      (listed_filter (fun j => j ∉ S) hM')).unique (listed_filter (fun j => j ∉ S) hM)
  have hS : ∀ (M : List SKey), ∀ w ∈ markIn S M, w.2 = true → w.1.1 ∈ S := by
    intro M w hw hw2
    obtain ⟨v,-,rfl⟩ := List.mem_map.1 hw
    exact of_decide_eq_true hw2
  set G := (sletters K).foldr readRow flat with hG
  have d := fold_deleted (G:=G) S (markIn S M) (hS M) (by rw [all_markIn]; exact hm) h0
  have d' := fold_deleted (G:=G) S (markIn S M') (hS M') (by rw [all_markIn]; exact hm') h0
  simp only [all_markIn, kept_markIn] at d d'
  rw [eM] at d'
  rw [e, e', eU, eK, List.foldr_append, List.foldr_append, List.foldr_append, List.foldr_append,
    ← hG]
  have l₁ := fold_mono (sletters U) (fun j => (d j).1) i
  have u₁ := fold_shift (sletters U) (fun j => (d j).2) i
  have l₂ := fold_mono (sletters U) (fun j => (d' j).1) i
  have u₂ := fold_shift (sletters U) (fun j => (d' j).2) i
  rw [abs_le]
  constructor <;> linarith

end Competition

end TetrominoDeposition.Cell
