/-
Le Chen. A common input and a price above the tie give a first crossing in a good window.
Book, Chapter 14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.HalfTarget
public import TetrominoDeposition.Mix.CrossSwap
public import TetrominoDeposition.Mix.ReachSites
public import TetrominoDeposition.Mix.SubWindow
public import TetrominoDeposition.Cell.SharedShift
public import TetrominoDeposition.Cell.SliceSizes

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {p : Race} {y i c : ℤ} {u b x r g Λ : ℝ} {n : Counts} {B : Bits} {α : unitInterval}
  {l M q : ℕ}

/-- `prefix_optimal` at every cut of the word. -/
lemma split_optimal (hy : 1 ≤ y) (u b : ℝ) (w v : List Launch) :
    Optimal (w.foldl send (runPair y u b)) (suffixHeight u v) (suffixHeight u (w ++ v) 0)
      (suffixHeight u (w ++ v) y - u*y + b) := by
  have hw : suffixHeight u (w ++ v) = (keepOrdinary w).foldr readRow (suffixHeight u v) := by
    rw [suffixHeight,keepOrdinary,List.filterMap_append,List.foldr_append]
    rfl
  refine ⟨aligned_fold w _ (aligned_start y hy _),?_,?_⟩
  · rw [line_projection,runPair,beginRace,pair_entries,hw]
    simpa only [zero_add] using wordDuality.1 (keepOrdinary w) 0 0 (suffixHeight u v)
  · rw [line_projection,runPair,beginRace,pair_entries,hw]
    have hh := wordDuality.1 (keepOrdinary w) y (b-u*y) (suffixHeight u v)
    convert hh using 1
    ring

/-- The race is not crossed at its start. -/
lemma race_uncrossed (y : ℤ) (u b : ℝ) (h : Profile ℝ) (x : ℝ) :
    ¬ crossed (runPair y u b) h x := by
  rintro ⟨j,hj,hx⟩
  change 0 < j at hj
  simp [paid,runPair,beginRace,start,hj.ne'] at hx

/-- With a common best site and a price above the tie the word ends crossed. -/
lemma shared_crossed (hy : 1 ≤ y) (W : List Launch) {t : ℤ}
    (hs : sharedAt (applyPair (start y 0) (keepOrdinary W)) (initialLine u) (suffixHeight u W 0)
      (suffixHeight u W y) t)
    (hb : suffixHeight u W 0 < suffixHeight u W y - u*y + b) :
    crossed (W.foldl send (runPair y u b)) (suffixHeight u []) (suffixHeight u W 0) := by
  have g := split_optimal hy u b W []
  rw [List.append_nil] at g
  have e : (W.foldl send (runPair y u b)).original =
      ⟨search 0 0 (keepOrdinary W),search y (b-u*y) (keepOrdinary W)⟩ := by
    rw [line_projection,runPair,beginRace,pair_entries]
  rw [pair_entries] at hs
  obtain ⟨h₁,h₂⟩ := hs
  dsimp only at h₁ h₂
  refine ⟨t,?_,?_⟩
  · by_contra! hc
    have h₃ := (g.order.1 t hc).1
    rw [e] at h₃
    dsimp only at h₃
    rw [reprice y (b-u*y)] at h₃
    have h₄ := add_le_add h₃ (le_refl ((initialLine u t : ℝ) : Value))
    rw [h₁,add_right_comm,h₂,← WithBot.coe_add,WithBot.coe_le_coe] at h₄
    linarith
  · rw [e]
    exact h₁

/-- The first launch at which a word becomes crossed. -/
lemma first_split (w : List Launch) (g : Optimal p (suffixHeight u w) x r)
    (hn : ¬ crossed p (suffixHeight u w) x)
    (hc : crossed (w.foldl send p) (suffixHeight u []) x) :
    ∃ A i D, w = A ++ (some i,true) :: D ∧
      ¬ crossed (A.foldl send p) (readRow (i,true) (suffixHeight u D)) x ∧
      crossed (send (A.foldl send p) (some i,true)) (suffixHeight u D) x := by
  induction w generalizing p with
  | nil => exact absurd hc hn
  | cons z w ih =>
    rcases z with ⟨_|i,e⟩
    · obtain ⟨A,i,D,rfl,h⟩ := ih (g.extra e) hn hc
      exact ⟨(none,e) :: A,i,D,rfl,h⟩
    · change Optimal p (readRow (i,e) (suffixHeight u w)) x r at g
      by_cases h : crossed (send p (some i,e)) (suffixHeight u w) x
      · obtain ⟨rfl,-⟩ := start_cut _ _ _ _ _ _ g hn h
        exact ⟨[],i,w,rfl,hn,h⟩
      · obtain ⟨A,k,D,rfl,h'⟩ := ih g.step h hc
        exact ⟨(some i,e) :: A,k,D,rfl,h'⟩

/-- Hence the word has a first crossing. -/
lemma first_exists (hy : 1 ≤ y) (W : List Launch) {t : ℤ}
    (hs : sharedAt (applyPair (start y 0) (keepOrdinary W)) (initialLine u) (suffixHeight u W 0)
      (suffixHeight u W y) t)
    (hb : suffixHeight u W 0 < suffixHeight u W y - u*y + b) :
    ∃ A i D, W = A ++ (some i,true) :: D ∧ FirstAt y u b A i D := by
  obtain ⟨A,i,D,rfl,h⟩ := first_split W (split_optimal hy u b [] W) (race_uncrossed _ _ _ _ _)
    (shared_crossed hy W hs hb)
  exact ⟨A,i,D,rfl,h⟩

/-- The left board is finite at the site of the first crossing. -/
lemma cross_reach (hy : 1 ≤ y) {A D : List Launch} (h : FirstAt y u b A i D) :
    ((A ++ [(some i,true)]).foldl send (runPair y u b)).original.left
      (crossSite y u b A i) ≠ ⊥ := by
  have hw := (first_crossing (prefix_optimal hy u b A D i true) h.1 h.2).win
  rw [List.foldl_append]
  intro he
  change (send (A.foldl send (runPair y u b)) (some i,true)).original.left
    ((send (A.foldl send (runPair y u b)) (some i,true)).cut+1) = ⊥ at he
  simp [paid,he] at hw

/-- Quiet pairs in one block on each side give the box. -/
lemma box_found {w : List Launch} (h₁ : ∃ m, c-2*l+1 ≤ m ∧ m < c-2*l+1+l ∧ Quiet m w)
    (h₂ : ∃ m, c+l ≤ m ∧ m < c+l+l ∧ Quiet m w) :
    ∃ (m : ℤ) (K : ℕ), BoxAt w l c m (m+K) ∧ c-2*l+1 ≤ m ∧ m+K < c+2*l ∧ 2*l ≤ K ∧
      K+2 ≤ 4*l := by
  classical
  obtain ⟨m₁,a₁,a₂,a₃⟩ := h₁
  obtain ⟨m₂,b₁,b₂,b₃⟩ := h₂
  obtain ⟨m,⟨hm,hm'⟩,hmax⟩ := Int.exists_greatest_of_bdd (P:=fun k => k+l ≤ c ∧ Quiet k w)
    ⟨c-l,fun z hz => by have := hz.1; omega⟩ ⟨m₁,by omega,a₃⟩
  obtain ⟨k,⟨hk,hk'⟩,hmin⟩ := Int.exists_least_of_bdd (P:=fun k => c+l ≤ k ∧ Quiet k w)
    ⟨c+l,fun z hz => hz.1⟩ ⟨m₂,b₁,b₃⟩
  have e₁ := hmax m₁ ⟨by omega,a₃⟩
  have e₂ := hmin m₂ ⟨b₁,b₃⟩
  have hK : m+((k-m).toNat : ℤ) = k := by omega
  refine ⟨m,(k-m).toNat,?_,by omega,by omega,by omega,by omega⟩
  rw [hK]
  refine ⟨⟨hm,hm',fun z hz hz' hq => ?_⟩,hk,hk',fun z hz hz' hq => ?_⟩
  · have := hmax z ⟨hz',hq⟩
    omega
  · have := hmin z ⟨hz,hq⟩
    omega

/-- A step of a function that passes a level. -/
lemma level_step (f : ℕ → ℕ) {a : ℕ} (h₀ : f 0 ≤ a) : ∀ M, a < f M →
    ∃ j < M, f j ≤ a ∧ a < f (j+1)
  | 0, h => absurd h (not_lt.2 h₀)
  | M+1, h => by
    by_cases h' : a < f M
    · obtain ⟨j,hj,h⟩ := level_step f h₀ M h'
      exact ⟨j,by omega,h⟩
    · exact ⟨M,by omega,not_lt.1 h',h⟩

/-- A marked letter lies in the middle word if the lengths say so. -/
lemma locate_letter {β : Type*} {U V R A₀ D₀ : List β} {z : β}
    (h : U ++ V ++ R = A₀ ++ z :: D₀) (h₁ : R.length ≤ D₀.length)
    (h₂ : D₀.length < (V ++ R).length) :
    ∃ A D, V = A ++ z :: D ∧ A₀ = U ++ A ∧ D₀ = D ++ R := by
  obtain ⟨D,rfl⟩ : R <:+ D₀ := List.suffix_of_suffix_length_le ⟨U ++ V,h⟩
    ⟨A₀ ++ [z],by simp⟩ h₁
  have h' : U ++ V = A₀ ++ z :: D := by
    refine List.append_cancel_right (bs:=R) ?_
    rw [h]
    simp
  have hl := congrArg List.length h'
  simp only [List.length_append,List.length_cons] at hl h₂
  obtain ⟨A,rfl⟩ : U <+: A₀ := List.prefix_of_prefix_length_le ⟨V,h'⟩ ⟨z :: D,rfl⟩ (by omega)
  rw [List.append_assoc] at h'
  exact ⟨A,D,List.append_cancel_left h',rfl,rfl⟩

section Slices

variable {d : ℤ} {L : ℕ} [NeZero L] {s t T h : Time}

lemma window_self : sliceWord d L n B t t = [] := by simp [sliceWord,windowWord]

lemma window_join (hn : regular n) (hst : s ≤ t) (htT : t ≤ T) :
    sliceWord d L n B s T = sliceWord d L n B t T ++ sliceWord d L n B s t := by
  have h₁ := slice_append hn B d L hst htT
  have h₂ := slice_append hn B d L (hst.trans htT) le_rfl
  rw [window_self,List.nil_append,h₁] at h₂
  exact (List.append_cancel_right h₂).symm

lemma grid_next (j : ℕ) (h : Time) : ((j+1 : ℕ) : Time)*h = j*h+h := by
  push_cast
  ring

/-- The word of k windows is their list, latest first. -/
lemma window_list (hn : regular n) (j k : ℕ) : ∃ Vs : List (List Launch), Vs.length = k ∧
    sliceWord d L n B (j*h) ((j+k : ℕ)*h) = Vs.flatten ∧
    ∀ V ∈ Vs, ∃ i < j+k, V = sliceWord d L n B (i*h) (i*h+h) := by
  induction k with
  | zero => exact ⟨[],rfl,window_self,by simp⟩
  | succ k ih =>
    obtain ⟨Vs,h₁,h₂,h₃⟩ := ih
    refine ⟨sliceWord d L n B ((j+k : ℕ)*h) ((j+k : ℕ)*h+h) :: Vs,by simp [h₁],?_,?_⟩
    · rw [List.flatten_cons,← h₂,← grid_next]
      refine window_join hn ?_ ?_ <;> gcongr <;> omega
    · intro V hV
      rcases List.mem_cons.1 hV with rfl|hV
      · exact ⟨j+k,by omega,rfl⟩
      · obtain ⟨i,hi,e⟩ := h₃ V hV
        exact ⟨i,by omega,e⟩

end Slices

/-- A finite word with a common best site and a price just above the tie: the first crossing is
found in one of the good windows. -/
theorem found_words (hn : regular n) (hy : 1 ≤ y) (hl : 1 ≤ l) {h : Time}
    (hG : ∀ j < M, GoodWindow α h Λ r l ((M+2)*l) n B (j*h)) (hq : (M+3)*l ≤ q) {t : ℤ}
    (hs : sharedAt (applyPair (start y 0) (keepOrdinary (packet (M*h) q n B))) (initialLine u)
      (suffixHeight u (packet (M*h) q n B) 0) (suffixHeight u (packet (M*h) q n B) y) t)
    (hb : suffixHeight u (packet (M*h) q n B) 0 <
      suffixHeight u (packet (M*h) q n B) y - u*y + b)
    (hg : suffixHeight u (packet (M*h) q n B) y - u*y + b -
      suffixHeight u (packet (M*h) q n B) 0 ≤ g) :
    ∃ j < M, FoundIn α h (-q:ℤ) (2*q+2) l Λ r y u b g
      (sliceWord (-q:ℤ) (2*q+2) n B (j*h+h) (M*h)) (sliceWord (-q:ℤ) (2*q+2) n B (j*h) (j*h+h))
      (sliceWord (-q:ℤ) (2*q+2) n B 0 (j*h)) := by
  let X := sliceWord (-q:ℤ) (2*q+2) n B
  obtain ⟨A₀,i,D₀,hW,hf⟩ := first_exists hy _ hs hb
  have cut {s t : Time} (hst : s ≤ t) (htT : t ≤ M*h) :
      packet (M*h) q n B = X t (M*h) ++ X s t ++ X 0 s := slice_append hn B _ _ hst htT
  have whole : packet (M*h) q n B = X 0 (M*h) := by
    have := cut zero_le le_rfl
    rwa [show X (M*h) (M*h) = [] from window_self,show X 0 0 = [] from window_self,
      List.nil_append,List.append_nil] at this
  -- the window of the first crossing
  obtain ⟨j,hj,h₁,h₂⟩ := level_step (fun j => (X 0 (j*h)).length) (a:=D₀.length)
    (by simp [X,window_self]) M (by
      rw [← whole,hW,List.length_append,List.length_cons]
      omega)
  rw [grid_next] at h₂
  have hjM : (j:Time)*h+h ≤ M*h := by
    rw [← grid_next]
    gcongr
    omega
  have hst : (j:Time)*h ≤ j*h+h := le_self_add
  have hW' := cut hst hjM
  rw [show X 0 (j*h+h) = X (j*h) (j*h+h) ++ X 0 (j*h) from window_join hn zero_le hst] at h₂
  obtain ⟨A,D,hX,rfl,rfl⟩ := locate_letter (hW'.symm.trans hW) h₁ h₂
  -- quiet pairs of the packet
  have quiet {k : ℕ} (hk : k < M) (d : ℤ) (hd : |d| ≤ ((M+2)*l : ℕ)) :
      ∃ m, d ≤ m ∧ m < d+l ∧ Quiet m (X (k*h) (k*h+h)) := by
    obtain ⟨m,h₁,h₂,h₃⟩ := (hG k hk).1 d hd
    obtain ⟨h₄,h₅⟩ := abs_le.1 hd
    have hq' : (M+2)*l+l ≤ q := by linarith
    exact ⟨m,h₁,h₂,((same_window n hn B _ _ le_self_add q).1 ((M+2)*l+l) m hq'
      (by push_cast at h₄ ⊢; linarith) (by push_cast at h₅ ⊢; linarith)).2 h₃⟩
  -- the reach of the search
  have reach : |crossSite y u b (X (j*h+h) (M*h) ++ A) i| ≤ ((M*l : ℕ) : ℤ) := by
    obtain ⟨Vs,e₁,e₂,e₃⟩ := window_list (d:=(-q:ℤ)) (L:=2*q+2) (B:=B) (h:=h) hn (j+1) (M-(j+1))
    rw [Nat.add_sub_cancel' hj,grid_next] at e₂
    rw [Nat.add_sub_cancel' hj] at e₃
    have hlen : (Vs ++ [A ++ [(some i,true)]]).length ≤ M := by
      rw [List.length_append,e₁,List.length_singleton]
      omega
    have hc := board_reach l ((M+2)*l) (Vs ++ [A ++ [(some i,true)]])
      (Nat.mul_le_mul_right l (by omega)) (fun V hV d hd => by
        rcases List.mem_append.1 hV with hV|hV
        · obtain ⟨k,hk,rfl⟩ := e₃ V hV
          exact quiet hk d hd
        · obtain rfl := List.mem_singleton.1 hV
          obtain ⟨m,h₁,h₂,h₃⟩ := quiet hj d hd
          refine ⟨m,h₁,h₂,fun z hz => h₃ z ?_⟩
          change z ∈ sliceWord _ _ n B _ _
          rw [show sliceWord (-q:ℤ) (2*q+2) n B (j*h) (j*h+h) = _ from hX]
          simp only [List.mem_append,List.mem_cons] at hz ⊢
          tauto) y u b (crossSite y u b (X (j*h+h) (M*h) ++ A) i) (by
        have e : (Vs ++ [A ++ [(some i,true)]]).flatten =
            (X (j*h+h) (M*h) ++ A) ++ [(some i,true)] := by
          rw [List.flatten_append,← e₂]
          simp [X]
        rw [e]
        exact cross_reach hy hf)
    refine hc.trans ?_
    exact_mod_cast Nat.mul_le_mul_right l hlen
  generalize hc : crossSite y u b (X (j*h+h) (M*h) ++ A) i = c at reach
  obtain ⟨r₁,r₂⟩ := abs_le.1 reach
  have eR : (((M+2)*l : ℕ) : ℤ) = ((M*l : ℕ) : ℤ) + 2*l := by
    push_cast
    ring
  have eq' : ((M*l : ℕ) : ℤ) + 3*l ≤ q := by
    have : (((M+3)*l : ℕ) : ℤ) ≤ q := by exact_mod_cast hq
    push_cast at this ⊢
    linarith
  obtain ⟨m,K,hB,k₁,k₂,k₃,k₄⟩ := box_found (w:=X (j*h) (j*h+h)) (l:=l) (c:=c)
    (quiet hj _ (abs_le.2 (by omega))) (quiet hj _ (abs_le.2 (by omega)))
  have : NeZero K := ⟨by omega⟩
  obtain ⟨g₁,g₂⟩ := (hG j hj).2 m K (abs_le.2 (by omega)) k₃ k₄
  have eK := (same_window n hn B (j*h) (j*h+h) hst q).2 m K (by omega) (by omega)
  refine ⟨j,hj,?_,A,i,m,K,⟨D,hX,hf⟩,?_,by omega,by push_cast; omega,k₃,k₄,?_,?_⟩
  · rw [← hW']
    exact hg
  · change BoxAt _ l (crossSite y u b (X (j*h+h) (M*h) ++ A) i) m (m+K)
    rw [hc]
    exact hB
  · rw [eK]
    exact g₁
  · rw [eK]
    exact g₂

end TetrominoDeposition.Mix
