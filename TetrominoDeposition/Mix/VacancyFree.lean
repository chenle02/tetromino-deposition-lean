/-
Le Chen. The launches at the vacancy change neither the heights, nor the first crossing, nor
its site, nor the box. So these depend on a window only through its outer letters and the
ordinary letters of the box.
-/
module

public import TetrominoDeposition.Mix.WindowClosure
public import TetrominoDeposition.Mix.HalfTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {y i m m' : ℤ} {u b g x : ℝ} {K K' l : ℕ} {U V V' R A A' D D' : List Launch}
  {p q : Race} {h : Profile ℝ}

/-- The price gap is at most g, and the first crossing lies in the window, with the box (m,m+K]. -/
def PlaceBox (l : ℕ) (y : ℤ) (u b g : ℝ) (U V R : List Launch) (m : ℤ) (K : ℕ) : Prop :=
  suffixHeight u (U ++ V ++ R) y - u*y + b - suffixHeight u (U ++ V ++ R) 0 ≤ g ∧
  ∃ A i, CrossesIn y u b U V R A i ∧ BoxAt V l (crossSite y u b (U ++ A) i) m (m+K)

lemma place_unique (hy : 1 ≤ y) (h : PlaceBox l y u b g U V R m K)
    (h' : PlaceBox l y u b g U V R m' K') : m = m' ∧ K = K' := by
  obtain ⟨-,A,i,c,q⟩ := h
  obtain ⟨-,A',i',c',q'⟩ := h'
  obtain ⟨rfl,rfl⟩ := crosses_unique first_unique hy c c'
  obtain ⟨e₁,e₂⟩ := box_unique q q'
  exact ⟨e₁,by omega⟩

/-- The launches at ordinary sites. -/
def ordinary (V : List Launch) : List Launch := V.filter fun z => z.1.isSome

lemma keep_ordinary (V : List Launch) : keepOrdinary (ordinary V) = keepOrdinary V := by
  induction V with
  | nil => rfl
  | cons z V ih =>
    obtain ⟨_|i,e⟩ := z
    · simpa [ordinary,keepOrdinary] using ih
    · simpa [ordinary,keepOrdinary] using ih

lemma ordinary_core (ho : p.original = q.original) (hc : p.cut = q.cut) (V : List Launch) :
    ((ordinary V).foldl send p).original = (V.foldl send q).original ∧
      ((ordinary V).foldl send p).cut = (V.foldl send q).cut := by
  induction V generalizing p q with
  | nil => exact ⟨ho,hc⟩
  | cons z V ih =>
    obtain ⟨_|i,e⟩ := z
    · exact ih (q:=send q (none,e)) ho hc
    · have hs := core_send ho hc (some i,e)
      exact ih hs.1 hs.2

lemma ordinary_height (U V R : List Launch) :
    suffixHeight u (U ++ ordinary V ++ R) = suffixHeight u (U ++ V ++ R) := by
  unfold suffixHeight
  congr 1
  have e (A B : List Launch) : keepOrdinary (A ++ B) = keepOrdinary A ++ keepOrdinary B :=
    List.filterMap_append
  rw [e,e,e,e,keep_ordinary]

lemma crossed_same (ho : p.original = q.original) (hc : p.cut = q.cut) :
    crossed p h x ↔ crossed q h x := by
  unfold crossed
  rw [ho,hc]

/-- The first crossing without the launches at the vacancy. -/
lemma first_ordinary : FirstAt y u b (U ++ ordinary A) i (ordinary D ++ R) ↔
    FirstAt y u b (U ++ A) i (D ++ R) := by
  have e₁ : suffixHeight u (ordinary D ++ R) = suffixHeight u (D ++ R) :=
    ordinary_height [] D R
  have e₂ : suffixHeight u ((U ++ ordinary A) ++ (some i,true) :: (ordinary D ++ R)) =
      suffixHeight u ((U ++ A) ++ (some i,true) :: (D ++ R)) := by
    have h₁ := ordinary_height (u:=u) U A ((some i,true) :: (ordinary D ++ R))
    have h₂ := ordinary_height (u:=u) (U ++ A ++ [(some i,true)]) D R
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have c := ordinary_core (p:=U.foldl send (runPair y u b)) rfl rfl A
  rw [← List.foldl_append,← List.foldl_append] at c
  have c' := core_send c.1 c.2 (some i,true)
  unfold FirstAt
  simp only [e₁,e₂]
  exact and_congr (not_congr (crossed_same c.1 c.2)) (crossed_same c'.1 c'.2)

lemma site_ordinary : crossSite y u b (U ++ ordinary A) i = crossSite y u b (U ++ A) i := by
  have c := ordinary_core (p:=U.foldl send (runPair y u b)) rfl rfl A
  rw [← List.foldl_append,← List.foldl_append] at c
  exact congrArg (· + 1) (core_send c.1 c.2 (some i,true)).2

lemma ordinary_split : ordinary (A ++ (some i,true) :: D) =
    ordinary A ++ (some i,true) :: ordinary D := by
  simp [ordinary]

/-- **The vacancy does not matter for the place of the first crossing.** -/
theorem place_ordinary : PlaceBox l y u b g U (ordinary V) R m K ↔
    PlaceBox l y u b g U V R m K := by
  have hs (j : ℤ) : (some j,true) ∈ ordinary V ↔ (some j,true) ∈ V := by simp [ordinary]
  unfold PlaceBox
  rw [ordinary_height]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨A₀,i,⟨D₀,hV,hf⟩,hb⟩
    obtain ⟨A,T,rfl,rfl,h₂⟩ := List.filter_eq_append_iff.1 hV
    obtain ⟨B,D,rfl,h₃,h₄,rfl⟩ := List.filter_eq_cons_iff.1 h₂
    have hB : ordinary B = [] := List.filter_eq_nil_iff.2 h₃
    have e : ordinary (A ++ B) = ordinary A := by
      change (A ++ B).filter _ = _
      rw [List.filter_append]
      exact (congrArg (ordinary A ++ ·) hB).trans (List.append_nil _)
    have hf' : FirstAt y u b (U ++ ordinary (A ++ B)) i (ordinary D ++ R) := by
      rw [e]
      exact hf
    have hb' : BoxAt (A ++ (B ++ (some i,true) :: D)) l
        (crossSite y u b (U ++ ordinary (A ++ B)) i) m (m+K) := by
      rw [e]
      exact (box_same hs).1 hb
    rw [site_ordinary] at hb'
    exact ⟨A ++ B,i,⟨D,by simp,first_ordinary.1 hf'⟩,hb'⟩
  · rintro ⟨A,i,⟨D,rfl,hf⟩,hb⟩
    refine ⟨ordinary A,i,⟨ordinary D,ordinary_split,first_ordinary.2 hf⟩,?_⟩
    rw [site_ordinary]
    exact (box_same hs).2 hb

lemma outer_ordinary (V : List Launch) : outerPart m K (ordinary V) = outerPart m K V := by
  unfold outerPart ordinary
  rw [List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  obtain ⟨_|j,e⟩ := z
  · simp [boxCode]
  · simp

/-- The box word without vacancy is given by its ordinary letters. -/
lemma box_ordinary (V : List Launch) : boxPart m K (ordinary V) =
    (dropVacancy K (boxPart m K V)).map fun z => (((z.1.val : ℕ) : ZMod (K+1)),z.2) := by
  have hK : ((K:ℕ) : ZMod (K+1)).val = K := ZMod.val_natCast_of_lt (Nat.lt_succ_self K)
  induction V with
  | nil => rfl
  | cons z V ih =>
    unfold boxPart ordinary dropVacancy at ih ⊢
    obtain ⟨_|j,e⟩ := z
    · simpa [boxCode,hK] using ih
    · by_cases hj : m < j ∧ j ≤ m+K
      · have h₁ : (j-m-1).toNat < K := by omega
        have h₂ : (((j-m-1).toNat : ℕ) : ZMod (K+1)).val = (j-m-1).toNat :=
          ZMod.val_natCast_of_lt (by omega)
        have h₃ : (((j-m-1).toNat : ℕ) : ZMod K).val = (j-m-1).toNat :=
          ZMod.val_natCast_of_lt h₁
        have hc : boxCode m K (some j,e) = some ((((j-m-1).toNat : ℕ) : ZMod (K+1)),e) := by
          simp only [boxCode,hj,and_self,ite_true]
        simp only [List.filter_cons,Option.isSome_some,ite_true,List.filterMap_cons,hc,h₁,h₂,h₃,
          List.map_cons]
        exact congrArg (_ :: ·) ih
      · simpa [boxCode,hj] using ih

/-- **free_vacancy.** The place of the first crossing depends on the window only through its outer
letters and the ordinary letters of the box. -/
theorem free_vacancy (hy : 1 ≤ y) (hu : 0 ≤ u) (ho : outerPart m K V = outerPart m K V')
    (hd : dropVacancy K (boxPart m K V) = dropVacancy K (boxPart m K V'))
    (h : PlaceBox l y u b g U V R m K) : PlaceBox l y u b g U V' R m K := by
  rw [← place_ordinary] at h ⊢
  obtain ⟨hg,A,i,hx,hb⟩ := h
  obtain ⟨pm,hh,hr⟩ := old_shape (b:=b) mix_swap cross_swap hy hu hb.1.2.1 hb.2.2.1
    (by rw [outer_ordinary,outer_ordinary,ho] :
      outerPart m K (ordinary V) = outerPart m K (ordinary V'))
    (by rw [box_ordinary,box_ordinary,hd]) U R
  obtain ⟨A',hx',hs,-⟩ := hr A i hx
  refine ⟨by rw [hh,hh]; exact hg,A',i,hx',?_⟩
  rw [hs]
  exact (box_perm pm).1 hb

end TetrominoDeposition.Mix
