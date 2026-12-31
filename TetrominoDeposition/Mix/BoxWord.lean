/-
Le Chen. The letters of a box as launches, and words with more layers. The map `decode` (m+1)
turns labels into launches and inverts `boxCode`. Each new word of a window comes from an old
word by deleting layers in the box.
-/
module

public import TetrominoDeposition.Mix.WindowShared

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {m j : ℤ} {K k M : ℕ} {V W : List Launch}

/-- The letters of a box word as launches. -/
def boxLaunches (m : ℤ) (K : ℕ) (X : List (Label (K+1))) : List Launch :=
  X.map (decode (m+1))

lemma code_decode (z : Label (K+1)) : boxCode m K (decode (m+1) z) = some z := by
  obtain ⟨i,e⟩ := z
  have hi : i.val < K+1 := ZMod.val_lt i
  have hc : ((i.val : ℕ) : ZMod (K+1)) = i := ZMod.natCast_zmod_val i
  by_cases h : i.val+1 < K+1
  · have h₁ : m < m+1+i.val ∧ m+1+i.val ≤ m+K := by omega
    have h₂ : (m+1+(i.val:ℤ)-m-1).toNat = i.val := by omega
    simp only [decode,h,ite_true,boxCode,h₁,and_self,h₂,hc]
  · have h₁ : K = i.val := by omega
    simp only [decode,h,ite_false,boxCode]
    rw [← hc,← h₁]

lemma decode_code {z : Launch} {a : Label (K+1)} (h : boxCode m K z = some a) :
    decode (m+1) a = z := by
  obtain ⟨_|i,e⟩ := z
  · obtain rfl : (((K:ℕ) : ZMod (K+1)),e) = a := Option.some.inj h
    simp [decode,ZMod.val_natCast_of_lt (Nat.lt_succ_self K)]
  · by_cases hi : m < i ∧ i ≤ m+K
    · simp only [boxCode,hi,and_self,ite_true,Option.some.injEq] at h
      subst h
      have h₁ : (i-m-1).toNat < K+1 := by omega
      have h₂ : (i-m-1).toNat+1 < K+1 := by omega
      simp only [decode,ZMod.val_natCast_of_lt h₁,h₂,ite_true,Prod.mk.injEq,Option.some.injEq,
        and_true]
      omega
    · simp only [boxCode,hi,ite_false] at h
      cases h

lemma boxPart_append : boxPart m K (V ++ W) = boxPart m K V ++ boxPart m K W :=
  List.filterMap_append

lemma outer_append : outerPart m K (V ++ W) = outerPart m K V ++ outerPart m K W :=
  List.filter_append ..

lemma boxPart_launches (X : List (Label (K+1))) : boxPart m K (boxLaunches m K X) = X := by
  induction X with
  | nil => rfl
  | cons z X ih =>
    have ih' : boxPart m K (X.map (decode (m+1))) = X := ih
    simp only [boxLaunches,List.map_cons,boxPart,List.filterMap_cons,code_decode]
    exact congrArg (z :: ·) ih'

lemma outside_launches (X : List (Label (K+1))) : outerPart m K (boxLaunches m K X) = [] := by
  refine List.filter_eq_nil_iff.2 fun z hz => ?_
  obtain ⟨a,_,rfl⟩ := List.mem_map.1 hz
  simp [code_decode]

section Counts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma shape_count {X : List (ι × Bool)} (h : ∀ a ∈ X, a.2 = false) (i : ι) :
    (shape X).1 i = X.countP fun a => a.1 = i := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    obtain ⟨j,e⟩ := a
    obtain rfl : e = false := ha
    simp only [shape,Pi.add_apply,ih',List.countP_cons,Pi.single_apply,decide_eq_true_eq]
    rw [Nat.add_comm]
    simp only [eq_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma stays_flat {n : ℕ} (f : Fin n → ι) : ∀ a ∈ stays f, a.2 = false := by
  intro a ha
  obtain ⟨k,rfl⟩ := (List.mem_ofFn' ..).1 ha
  rfl

omit [Fintype ι] in
lemma stays_count {n : ℕ} (f : Fin n → ι) (i : ι) :
    (stays f).countP (fun a => a.1 = i) = tally f i := by
  rw [← shape_count (stays_flat f)]
  have := shape_stays f []
  rw [List.append_nil] at this
  rw [this]
  simp [shape]

/-- A word with c stays at every site. -/
lemma layer_word (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℕ) :
    ∃ X : List (ι × Bool), (∀ a ∈ X, a.2 = false) ∧
      ∀ Y, shape (X ++ Y) = ((fun i => c + (shape Y).1 i),(shape Y).2) := by
  induction c with
  | zero => exact ⟨[],by simp,fun Y => by simp⟩
  | succ c ih =>
    obtain ⟨X,h₁,h₂⟩ := ih
    let f := (Fintype.equivFin ι).symm
    have hf (i : ι) : tally f i = 1 := by
      refine card_eq_one.2 ⟨f.symm i,?_⟩
      ext k
      simp [Equiv.eq_symm_apply]
    refine ⟨stays f ++ X,fun a ha => ?_,fun Y => ?_⟩
    · exact (List.mem_append.1 ha).elim (stays_flat _ a) (h₁ a)
    · rw [List.append_assoc,shape_stays,h₂]
      refine Prod.ext (funext fun i => ?_) rfl
      simp only [Pi.add_apply,hf]
      omega

end Counts

lemma launches_flat {X : List (Label (K+1))} (h : ∀ a ∈ X, a.2 = false) :
    ∀ a ∈ boxLaunches m K X, a.2 = false := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.1 ha
  exact h z hz

/-- A site of the box is visited as often as its label occurs. -/
lemma visits_site (X : List (Label (K+1))) (z : ZMod (K+1)) (hz : z.val < K) :
    visits (m+1+z.val) (boxLaunches m K X) = X.countP fun a => a.1 = z := by
  unfold visits boxLaunches
  rw [List.countP_map]
  refine List.countP_congr fun a _ => ?_
  simp only [Function.comp_apply,decide_eq_true_eq]
  constructor
  · intro h
    by_cases ha : a.1.val+1 < K+1
    · simp only [decode,ha,ite_true,Option.some.injEq] at h
      exact ZMod.val_injective _ (by omega)
    · simp only [decode,ha,ite_false] at h
      cases h
  · rintro rfl
    have : a.1.val+1 < K+1 := by omega
    simp only [decode,this,ite_true]

lemma visits_outside (X : List (Label (K+1))) (hj : j ∉ Set.Ioc m (m+K)) :
    visits j (boxLaunches m K X) = 0 := by
  unfold visits boxLaunches
  rw [List.countP_map]
  refine List.countP_eq_zero.2 fun a _ h => hj ?_
  simp only [Function.comp_apply,decide_eq_true_eq] at h
  by_cases ha : a.1.val+1 < K+1
  · simp only [decode,ha,ite_true,Option.some.injEq] at h
    rw [Set.mem_Ioc]
    omega
  · simp only [decode,ha,ite_false] at h
    cases h

lemma count_vacancy (X : List (Label (K+1))) :
    (boxLaunches m K X).countP (fun a => a.1 = none) =
      X.countP fun a => a.1 = ((K:ℕ) : ZMod (K+1)) := by
  unfold boxLaunches
  rw [List.countP_map]
  refine List.countP_congr fun a _ => ?_
  have hK : ((K:ℕ) : ZMod (K+1)).val = K := ZMod.val_natCast_of_lt (Nat.lt_succ_self K)
  have ha := ZMod.val_lt a.1
  simp only [Function.comp_apply,decide_eq_true_eq]
  constructor
  · intro h
    by_cases hv : a.1.val+1 < K+1
    · simp only [decode,hv,ite_true] at h
      cases h
    · exact ZMod.val_injective _ (by omega)
  · intro h
    have : ¬ a.1.val+1 < K+1 := by rw [h,hK]; omega
    simp only [decode,this,ite_false]

/-- A site of the box has a label. -/
lemma site_label (hj : j ∈ Set.Ioc m (m+K)) :
    ∃ z : ZMod (K+1), z.val < K ∧ j = m+1+z.val := by
  rw [Set.mem_Ioc] at hj
  have h : ((((j-m-1).toNat : ℕ)) : ZMod (K+1)).val = (j-m-1).toNat :=
    ZMod.val_natCast_of_lt (by omega)
  exact ⟨((j-m-1).toNat : ℕ),by omega,by omega⟩

/-- c layers of the box in front of a word. -/
lemma add_layers (m : ℤ) (K c : ℕ) :
    ∃ A : List Launch, (∀ a ∈ A, a.2 = false) ∧ outerPart m K A = [] ∧
      (∀ j ∈ Set.Ioc m (m+K), visits j A = c) ∧ (∀ j ∉ Set.Ioc m (m+K), visits j A = 0) ∧
      ∀ V, shape (boxPart m K (A ++ V)) =
        ((fun i => c + (shape (boxPart m K V)).1 i),(shape (boxPart m K V)).2) := by
  obtain ⟨X,h₁,h₂⟩ := layer_word (ZMod (K+1)) c
  refine ⟨boxLaunches m K X,launches_flat h₁,outside_launches X,fun j hj => ?_,
    fun j hj => visits_outside X hj,fun V => ?_⟩
  · obtain ⟨z,hz,rfl⟩ := site_label hj
    rw [visits_site X z hz,← shape_count h₁]
    have := h₂ []
    rw [List.append_nil] at this
    rw [this]
    simp [shape]
  · rw [boxPart_append,boxPart_launches,h₂]

/-- The deleted layers of the later runs are put back behind their sticky launches. -/
lemma thicken_runs (w' : List Launch) (D : Cuts (ZMod (K+1))) (hD : ∀ p ∈ D, Fit p.2.1 p.2.2)
    (h : (shape (boxPart m K w')).2 = newRuns D) :
    ∃ w, Pare (Set.Ioc m (m+K)) (D.map fun p => p.2.2).sum w w' ∧
      shape (boxPart m K w) = ((shape (boxPart m K w')).1,oldRuns D) ∧
      outerPart m K w = outerPart m K w' := by
  induction w' generalizing D with
  | nil =>
    cases D with
    | nil => exact ⟨[],Pare.nil,rfl,rfl⟩
    | cons p D => simp [boxPart,shape,newRuns] at h
  | cons z w' ih =>
    have keep {S : ℕ} {w : List Launch} (hw : Pare (Set.Ioc m (m+K)) S w w') :
        Pare (Set.Ioc m (m+K)) S (z :: w) (z :: w') := by
      obtain ⟨i,_|_⟩ := z
      · have := Pare.run (k:=0) (A:=[(i,false)]) (A':=[(i,false)]) (by simp) (by simp)
          (fun _ _ => rfl) (fun _ _ => rfl) hw
        simpa using this
      · exact Pare.sticky i hw
    cases hz : boxCode m K z with
    | none =>
      have e (v : List Launch) : boxPart m K (z :: v) = boxPart m K v := by simp [boxPart,hz]
      have o (v : List Launch) : outerPart m K (z :: v) = z :: outerPart m K v := by
        simp [outerPart,hz]
      rw [e] at h ⊢
      obtain ⟨w,h₁,h₂,h₃⟩ := ih D hD h
      exact ⟨z :: w,keep h₁,by rw [e,h₂],by rw [o,o,h₃]⟩
    | some a =>
      have e (v : List Launch) : boxPart m K (z :: v) = a :: boxPart m K v := by simp [boxPart,hz]
      have o (v : List Launch) : outerPart m K (z :: v) = outerPart m K v := by
        simp [outerPart,hz]
      have hs : a.2 = z.2 := by
        have := decode_code hz
        rw [← this]
        rfl
      obtain ⟨i,_|_⟩ := a
      · rw [e] at h ⊢
        obtain ⟨w,h₁,h₂,h₃⟩ := ih D hD h
        exact ⟨z :: w,keep h₁,by rw [e]; simp only [shape,h₂],by rw [o,o,h₃]⟩
      · rw [e] at h ⊢
        cases D with
        | nil => simp [shape,newRuns] at h
        | cons p D =>
          obtain ⟨i',n,c⟩ := p
          simp only [shape,newRuns,List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
          obtain ⟨⟨rfl,hn⟩,ht⟩ := h
          obtain ⟨w,h₁,h₂,h₃⟩ := ih D (fun q hq => hD q (List.mem_cons_of_mem _ hq)) ht
          obtain ⟨A,a₁,a₂,a₃,a₄,a₅⟩ := add_layers m K c
          have hw := Pare.run (k:=c) (A':=[]) a₁ (by simp) (fun j hj => by rw [a₃ j hj]; simp [visits])
            (fun j hj => by rw [a₄ j hj]; simp [visits]) h₁
          obtain ⟨l,b⟩ := z
          obtain rfl : true = b := hs
          refine ⟨(l,true) :: (A ++ w),Pare.sticky l hw,?_,?_⟩
          · rw [e]
            simp only [shape,a₅,h₂,oldRuns,List.map_cons,hn]
            have hf := (hD _ List.mem_cons_self).le
            have : (fun i => c + (n i - c)) = n := funext fun i => by
              have := hf i
              simp only at this
              omega
            rw [this]
          · rw [o,o,outer_append,a₂,h₃]
            rfl

/-- **thicken_pare.** A word whose box shape has lost layers comes from a word with the old shape
and the same launches outside the box. -/
theorem thicken_pare (w' : List Launch) (n : ZMod (K+1) → ℕ) (k : ℕ) (D : Cuts (ZMod (K+1)))
    (hf : Fits n k D) (h : shape (boxPart m K w') = (fun i => n i - k,newRuns D)) :
    ∃ w, Pare (Set.Ioc m (m+K)) (lost k D) w w' ∧ shape (boxPart m K w) = (n,oldRuns D) ∧
      outerPart m K w = outerPart m K w' := by
  obtain ⟨w,h₁,h₂,h₃⟩ := thicken_runs w' D hf.2 (by rw [h])
  obtain ⟨A,a₁,a₂,a₃,a₄,a₅⟩ := add_layers m K k
  refine ⟨A ++ w,?_,?_,?_⟩
  · exact Pare.run (A':=[]) a₁ (by simp) (fun j hj => by rw [a₃ j hj]; simp [visits])
      (fun j hj => by rw [a₄ j hj]; simp [visits]) h₁
  · rw [a₅,h₂,h]
    refine Prod.ext (funext fun i => ?_) rfl
    have := hf.1.le i
    simp only
    omega
  · rw [outer_append,a₂,h₃]
    rfl

/-- **slab_counts.** The letters of a slab word as launches: the leading site z has the largest
count, no launch lies outside the box, and the vacancy is ahead of z by at least w. -/
theorem slab_counts (a b w : ℕ) (z : ZMod (K+1)) (hz : z ≠ ((K:ℕ) : ZMod (K+1)))
    (f : Fin (a+b) → ZMod (K+1)) (hf : f ∈ slabWords a b w ((K:ℕ) : ZMod (K+1)) z) :
    ∃ A B : List Launch, (∀ x ∈ A, x.2 = false) ∧ (∀ x ∈ B, x.2 = false) ∧
      (∀ v, boxLaunches m K (slabList a b ((K:ℕ) : ZMod (K+1)) f) ++ v = slab A B v) ∧
      (∀ j ∈ Set.Ioc m (m+K), visits j A + visits j B ≤ tally f z) ∧
      (∀ j ∉ Set.Ioc m (m+K), visits j A + visits j B = 0) ∧
      visits (m+1+z.val) A + visits (m+1+z.val) B = tally f z ∧
      (w:ℝ) ≤ lead (m+1+z.val) A := by
  let o : ZMod (K+1) := ((K:ℕ) : ZMod (K+1))
  have ho : o.val = K := ZMod.val_natCast_of_lt (Nat.lt_succ_self K)
  let A₀ := stays fun k => f (Fin.castAdd b k)
  let B₀ := stays fun k => f (Fin.natAdd a k)
  have split (i : ZMod (K+1)) : (A₀.countP fun x => x.1 = i) + (B₀.countP fun x => x.1 = i) =
      tally f i := by
    rw [← stays_count f i,← List.countP_append]
    congr 1
    simp only [A₀,B₀,stays]
    exact (List.ofFn_add (f:=fun k : Fin (a+b) => (f k,false))).symm
  have site (i : ZMod (K+1)) (h : i ≠ o) : i.val < K := by
    have h₁ := ZMod.val_lt i
    have h₂ : i.val ≠ K := fun e => h (ZMod.val_injective _ (e.trans ho.symm))
    omega
  obtain ⟨h₁,h₂⟩ := (mem_filter.1 hf).2
  refine ⟨boxLaunches m K A₀,boxLaunches m K B₀,launches_flat (stays_flat _),
    launches_flat (stays_flat _),fun v => ?_,fun j hj => ?_,fun j hj => ?_,?_,?_⟩
  · have : decode (m+1) (o,true) = ((none,true) : Launch) := by simp [decode,ho]
    simp only [boxLaunches,slabList,List.map_append,List.map_cons,slab,List.append_assoc,
      List.cons_append]
    exact congrArg (fun x => List.map _ A₀ ++ x :: (List.map _ B₀ ++ v)) this
  · obtain ⟨i,hi,rfl⟩ := site_label hj
    rw [visits_site _ i hi,visits_site _ i hi,split]
    exact h₂ i fun e => by rw [e] at hi; exact absurd ho hi.ne
  · rw [visits_outside _ hj,visits_outside _ hj]
  · rw [visits_site _ z (site z hz),visits_site _ z (site z hz),split]
  · have e := count_vacancy (m:=m) A₀
    have e' := visits_site (m:=m) A₀ z (site z hz)
    unfold visits at e'
    unfold lead
    rw [e,e',stays_count,stays_count,le_sub_iff_add_le,add_comm]
    exact_mod_cast h₁

lemma words_finite {β : Type*} [Finite β] (N : ℕ) : {W : List β | W.length = N}.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin N → β) → List β)).subset ?_
  rintro W rfl
  exact ⟨W.get,List.ofFn_get W⟩

/-- **made_finite.** Finitely many marks make finitely many words. -/
theorem made_finite {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : Finset (Mark ι))
    (o : ι) (w : ℕ) : {W | ∃ m ∈ E, ∃ l, m.makes o w l W}.Finite := by
  have hsub : {W | ∃ m ∈ E, ∃ l, m.makes o w l W} ⊆ ⋃ m ∈ E, {W : List (ι × Bool) |
      W.length = stayCount m.n m.t + m.t.length + 1 + (stayCount m.n' m.t' + m.t'.length)} := by
    rintro W ⟨m,hm,l,q,U,V,f,⟨h₁,h₂,h₃,h₄,h₅⟩,⟨k₁,k₂,k₃⟩,-,hU,hV,rfl,-⟩
    refine Set.mem_biUnion hm ?_
    have e₁ := word_size U
    have e₂ := word_size V
    have s₁ := stays_lost _ _ _ k₁
    have s₂ := stays_lost _ _ _ k₂
    rw [hU] at e₁
    rw [hV] at e₂
    rw [Nat.mul_add] at k₃
    have l₁ : (oldRuns q.D).length = (newRuns q.D).length := by simp [oldRuns,newRuns]
    have l₂ : (oldRuns q.D').length = (newRuns q.D').length := by simp [oldRuns,newRuns]
    simp only [Set.mem_ofPred_eq,← h₁,← h₂,← h₄,← h₅,List.length_append,List.length_cons,
      slabList_length,l₁,l₂] at e₁ e₂ ⊢
    omega
  refine Set.Finite.subset (E.finite_toSet.biUnion fun m _ => ?_) hsub
  exact words_finite _

/-- The line letters see only the cut, and the cut only the original boards. -/
lemma core_send {p q : Race} (h : p.original = q.original) (hc : p.cut = q.cut) (z : Launch) :
    (send p z).original = (send q z).original ∧ (send p z).cut = (send q z).cut := by
  obtain ⟨_|i,e⟩ := z
  · exact ⟨h,hc⟩
  · simp only [send,h,hc,and_self]

lemma core_word {p q : Race} (h : p.original = q.original) (hc : p.cut = q.cut)
    (V : List Launch) : (V.foldl send p).original = (V.foldl send q).original ∧
      (V.foldl send p).cut = (V.foldl send q).cut := by
  induction V generalizing p q with
  | nil => exact ⟨h,hc⟩
  | cons z V ih => exact ih (core_send h hc z).1 (core_send h hc z).2

/-- **line_core.** The line word depends only on the original boards and the cut. -/
theorem line_core {p q : Race} (h : p.original = q.original) (hc : p.cut = q.cut)
    (V : List Launch) : lineWord p V = lineWord q V := by
  induction V generalizing p q with
  | nil => rfl
  | cons z V ih =>
    simp only [lineWord,hc,ih (core_send h hc z).1 (core_send h hc z).2]

end TetrominoDeposition.Mix
