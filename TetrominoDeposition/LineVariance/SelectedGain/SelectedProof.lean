/- Le Chen. T:line-variance. Supply of AncestorGain.SelectedGaps. Book, Chapter 13. -/
module

public import TetrominoDeposition.LineVariance.SelectedGain.SelectedTarget
import TetrominoDeposition.Cell.LocateSlice
import TetrominoDeposition.Cell.RecordView

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace TetrominoDeposition.LineVariance.SelectedGain

open Filter Graphical EveryJar SelectedSpacing AncestorGain
open Cell.Competition (sliceEnd slice_sorted slice_zero slice_last slice_bounds bin_exists
  bin_unique window_focus filter_focus)

namespace Select

private abbrev Labels (q : ℕ) := List (Ring.Letter (2*q+2))
private abbrev Word := List JarLetter
private abbrev Picker := Word → Option Occurrence

variable {q : ℕ} {T : Time} {n : Counts} {b : Marks} {i m : ℕ} {d p : ℤ}

private abbrev site (q : ℕ) (j : ZMod (2*q+2)) : ℤ := (-q : ℤ) + j.val
private abbrev loc (q : ℕ) : Ring.Letter (2*q+2) → JarLetter := jarLocate (-q : ℤ)
private abbrev raw (X : Labels q) := X.map (jarDecode (-q : ℤ))
private abbrev ord (X : Labels q) : Word := jarOrdinary (raw X)
private abbrev win (q : ℕ) (n : Counts) (b : Marks) := windowWord (-q : ℤ) (2*q+2) n b
private abbrev low (q : ℕ) (n : Counts) (b : Marks) (T : Time) (i : ℕ) :=
  win q n b 0 (sliceEnd T i)
private abbrev mid (q : ℕ) (n : Counts) (b : Marks) (T : Time) (i : ℕ) :=
  win q n b (sliceEnd T i) (sliceEnd T (i+1))
private abbrev high (q : ℕ) (n : Counts) (b : Marks) (T : Time) (i : ℕ) :=
  win q n b (sliceEnd T (i+1)) T
private abbrev size (q : ℕ) (n : Counts) (b : Marks) (T : Time) (i : ℕ) :=
  (ord (low q n b T i)).length

private theorem site_inj (q : ℕ) : Function.Injective (site q) := by
  intro j k h
  exact ZMod.val_injective _ (by unfold site at h; omega)

private theorem loc_inj (q : ℕ) : Function.Injective (loc q) := by
  intro x y h
  exact Prod.ext (site_inj q (congrArg Prod.fst h)) (show x.2 = y.2 from congrArg (fun z : JarLetter => z.2) h)

private theorem ordinary_iff (j : ZMod (2*q+2)) : j.val + 1 < 2*q+2 ↔ j ≠ -1 := by
  have e : ((-1 : ZMod (2*q+2))).val = 2*q+1 := by
    have eq : ((2*q+1 : ℕ) : ZMod (2*q+2)) = -1 := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_succ]
      exact ZMod.natCast_self (2*q+2)
    rw [← eq, ZMod.val_natCast_of_lt (by omega)]
  have := j.val_lt
  rw [Ne, ← (ZMod.val_injective _).eq_iff, e]
  omega

private theorem ord_add (X Z : Labels q) : ord (X ++ Z) = ord X ++ ord Z := by
  simp only [ord,raw,List.map_append,jarOrdinary,List.filterMap_append]

private theorem decode (x : Ring.Letter (2*q+2)) :
    jarDecode (-q : ℤ) x = if x.1 = -1 then (none,x.2) else ordinary (loc q x) := by
  unfold jarDecode
  by_cases e : x.1 = -1
  · rw [ite_eq_right (mt (ordinary_iff x.1).mp (not_not.mpr e)),ite_eq_left e]
  · rw [ite_eq_left ((ordinary_iff x.1).mpr e),ite_eq_right e]
    rfl

private theorem ord_cons (x : Ring.Letter (2*q+2)) (X : Labels q) :
    ord (x :: X) = if x.1 = -1 then ord X else loc q x :: ord X := by
  unfold ord raw
  rw [List.map_cons, decode]
  split <;> rfl

private def mask (q : ℕ) (f : ℤ → Bool) (j : ZMod (2*q+2)) :=
  if j = -1 then true else f (site q j)

private abbrev selected (f : ℤ → Bool) (X : Labels q) :=
  X.filter fun z => mask q f z.1
private abbrev keptLabels (f : ℤ → Bool) (X : Labels q) :=
  (selected f X).filter fun z => z.1 != -1
private abbrev rest (f : ℤ → Bool) (X : Labels q) :=
  X.filter fun z => !(mask q f z.1)

private theorem parts (f : ℤ → Bool) (X : Labels q) :
    (keptLabels f X).map (loc q) = inside f (ord X) ∧
    (rest f X).map (loc q) = outside f (ord X) ∧
    raw (selected f X) = marked f (raw X) := by
  induction X with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons z X ih =>
    rw [ord_cons]
    simp only [keptLabels, selected, rest, List.filter_cons, raw, List.map_cons,
      marked, decode] at ih ⊢
    by_cases e : z.1 = -1
    · have h1 : mask q f (-1) = true := ite_eq_left rfl
      simp only [h1, e, ↓reduceIte, bne_self_eq_false, Bool.not_true, Bool.false_eq_true,
        Option.elim_none, List.map_cons, List.filter_cons,decode]
      exact ⟨ih.1,ih.2.1,congrArg ((none,z.2) :: ·) ih.2.2⟩
    · have h0 : (z.1 != -1) = true := by simpa using e
      have h1 : mask q f z.1 = f (site q z.1) := ite_eq_right e
      have h2 : (loc q z).1 = site q z.1 := rfl
      cases k : f (site q z.1) <;>
        simp only [h1,k,e,↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          h0, List.map_cons, decode, List.filter_cons, inside, outside, ordinary, Option.elim_some,
          h2, List.cons.injEq, true_and] at ih ⊢ <;> exact ih

private theorem all_raw (q : ℕ) (hn : good n) (b : Marks) (T : Time) :
    jarBoxLaunches n b T q = raw (win q n b 0 T) := by
  have hz : Ring.total (Ring.sites (2*q+2) (shift (-q : ℤ) n)) 0 = 0 :=
    Finset.sum_eq_zero fun j _ => (hn.1 (j.val + (-q : ℤ))).1
  simp only [jarBoxLaunches,jarSegment,jarCount,raw,win,windowWord,hz,Nat.sub_zero,Nat.zero_add]
  rfl

private theorem split_win (hw : WindowRecords.{0}) (q : ℕ) (hn : good n) (b : Marks)
    (hT : 2 ≤ T) (hi : i < ⌈(T:ℝ)⌉₊) :
    win q n b 0 T = high q n b T i ++ mid q n b T i ++ low q n b T i := by
  obtain ⟨hs,ht,_⟩ := slice_bounds hT hi
  exact ((hw (-q : ℤ) (2*q+2) _ _ T hs ht).1 n hn.1 b).1

private theorem extend (hw : WindowRecords.{0}) (q : ℕ) (hn : good n) (b : Marks)
    (T : Time) {i j : ℕ} (h : i ≤ j) :
    low q n b T j = win q n b (sliceEnd T i) (sliceEnd T j) ++ low q n b T i := by
  have e := ((hw (-q : ℤ) (2*q+2) _ _ _ (slice_sorted T h) le_rfl).1 n hn.1 b).1
  have nil (t : Time) : win q n b t t = [] := by simp [win,windowWord]
  change _ = win q n b (sliceEnd T j) (sliceEnd T j) ++ _ ++ _ at e
  rw [nil,List.nil_append] at e
  exact e

private theorem size_step (hw : WindowRecords.{0}) (q : ℕ) (hn : good n) (b : Marks)
    (T : Time) (i : ℕ) :
    size q n b T (i+1) = (ord (mid q n b T i)).length + size q n b T i := by
  unfold size
  rw [extend hw q hn b T (Nat.le_succ i), ord_add,List.length_append]

-- The least separated mask containing a depends only on membership.
private def least (X : Word) (a : ℤ) (j : ℤ) : Bool := by
  classical
  exact decide (∀ f : ℤ → Bool, f a = true → separated f X → f j = true)

private theorem least_iff {X : Word} {a j : ℤ} : least X a j = true ↔
    ∀ f : ℤ → Bool, f a = true → separated f X → f j = true := by
  classical
  exact decide_eq_true_iff

private theorem center (X : Word) (a : ℤ) : least X a a = true :=
  least_iff.mpr fun _ h _ => h

private theorem least_same {X Y : Word} (h : ∀ w, w ∈ X ↔ w ∈ Y) (a : ℤ) :
    least X a = least Y a := by
  have k (f : ℤ → Bool) : separated f X ↔ separated f Y := by
    unfold separated
    simp only [h]
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [least_iff,k]

private theorem sep (X : Word) (a : ℤ) : separated (least X a) X := by
  intro z hz w hw u v
  by_contra! e
  have h : least X a w.1 = true := by
    apply least_iff.mpr
    intro f h1 hf
    by_contra! h2
    exact e.not_gt (hf z hz w hw (least_iff.mp u f h1 hf) (by simpa using h2))
  simp [v] at h

private theorem rank_add (a : ℤ) (X Y : Word) :
    rankAt a (X ++ Y) = rankAt a X + rankAt a Y := by simp [rankAt]

private theorem rank_in {a : ℤ} {f : ℤ → Bool} (hf : f a = true) (X : Word) :
    rankAt a (inside f X) = rankAt a X := by
  unfold rankAt inside
  rw [List.filter_filter]
  congr 2
  funext z
  by_cases h : z.1 = a <;> simp [h,hf]

private theorem hist (X : Labels q) (a : ℤ) :
    rankAt a (ord X) = (X.filter fun z => z.1 != -1 && site q z.1 == a).length := by
  induction X with
  | nil => rfl
  | cons z X ih =>
    rw [ord_cons]
    by_cases h : z.1 = -1
    · simpa [h] using ih
    · by_cases k : site q z.1 = a <;>
        simp [h,List.filter_cons,rankAt,loc,jarLocate,site] at k ih ⊢ <;> simp [k,ih]

private theorem hist_bound (hw : WindowRecords.{0}) (hn : good n) (b : Marks)
    (T : Time) (i q : ℕ) (a : ℤ) :
    rankAt a (ord (mid q n b T i)) ≤ multiplicity n T i a := by
  rw [hist]
  by_cases h : ∃ j, site q j = a
  · obtain ⟨j,rfl⟩ := h
    have e := ((hw (-q : ℤ) (2*q+2) _ _ _ (slice_sorted T (Nat.le_succ i)) le_rfl).1
      n hn.1 b).2 j
    unfold SelectedSpacing.multiplicity
    change _ ≤ n (-(q:ℤ) + j.val) _ - n (-(q:ℤ) + j.val) _
    rw [add_comm (- (q : ℤ)), ← e]
    have l := List.length_filter_le (fun z : Ring.Letter (2*q+2) => z.1 != -1)
      ((mid q n b T i).filter fun z => z.1 == j)
    rw [List.filter_filter] at l
    convert l using 3
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [(site_inj q).eq_iff]
  · have nil : ((mid q n b T i).filter fun z => z.1 != -1 && site q z.1 == a) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z _
      simp [show site q z.1 ≠ a from fun k => h ⟨_,k⟩]
    rw [nil]
    exact Nat.zero_le _

private theorem count_bound {X : Word} {f : ℤ → Bool} {F : Finset ℤ}
    (h : ∀ a, f a = true → a ∈ F) :
    (inside f X).length ≤ ∑ a ∈ F, rankAt a X := by
  induction X with
  | nil => simp [inside,rankAt]
  | cons w X ih =>
    have step (a : ℤ) : rankAt a (w :: X) =
        (if w.1 = a then 1 else 0) + rankAt a X := by
      by_cases e : w.1 = a <;> simp [rankAt,e,Nat.add_comm]
    rw [Finset.sum_congr rfl (fun a _ => step a),Finset.sum_add_distrib,Finset.sum_ite_eq]
    cases e : f w.1 with
    | true => simpa [inside,e,h _ e, Nat.add_comm] using ih
    | false =>
      exact le_trans (by simpa [inside,e] using ih) (Nat.le_add_left _ _)

private theorem small (hw : WindowRecords.{0}) (hn : good n)
    (hi : i < ⌈(T:ℝ)⌉₊) (lists : goodLists n T m) {z : JarLetter}
    (hz : z ∈ ord (mid q n b T i)) (bound : |(z.1 : ℝ)| ≤ 402 * (T:ℝ) + 8) :
    (inside (least (ord (mid q n b T i)) z.1) (ord (mid q n b T i))).length ≤ m := by
  let X := ord (mid q n b T i)
  have pos (w : JarLetter) (h : w ∈ X) : 0 < SelectedSpacing.multiplicity n T i w.1 := by
    refine lt_of_lt_of_le ?_ (hist_bound hw hn b T i q w.1)
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨h,beq_self_eq_true _⟩)
  obtain ⟨F,he,hF⟩ := lists.2 i hi z.1 (pos z hz)
  let f (a : ℤ) := decide (a ∈ F)
  have self : f z.1 = true := by
    apply decide_eq_true
    change z.1 ∈ (F : Set ℤ)
    rw [he]
    exact Relation.ReflTransGen.refl
  have hs : separated f X := by
    intro x hx y hy h1 h2
    by_contra! h
    have h3 : x.1 ∈ (F : Set ℤ) := of_decide_eq_true h1
    rw [he] at h3
    have h4 : y.1 ∈ (F : Set ℤ) := by
      rw [he]
      exact Relation.ReflTransGen.tail h3 ⟨pos x hx,pos y hy,h⟩
    have h5 : f y.1 = true := decide_eq_true h4
    simp [h2] at h5
  apply le_trans _ (hF bound)
  exact (count_bound (F := F) (fun a ha => of_decide_eq_true
    (least_iff.mp ha f self hs))).trans (Finset.sum_le_sum fun a _ => hist_bound hw hn b T i q a)

private abbrev pre (o : Occurrence) (L : Word) := if o.wait then L ++ [o.z] else L
private abbrev post (o : Occurrence) (R : Word) := if o.wait then R else o.z :: R

private theorem pre_post (o : Occurrence) (L R : Word) :
    pre o L ++ post o R = L ++ o.z :: R := by
  cases h : o.wait <;> simp [pre,post,h]

private theorem pre_outer (o : Occurrence) (U L : Word) :
    pre o (U ++ L) = U ++ pre o L := by
  cases h : o.wait <;> simp [pre,h]

private theorem post_outer (o : Occurrence) (R W : Word) :
    post o (R ++ W) = post o R ++ W := by
  cases h : o.wait <;> simp [post,h]

private theorem focus (o : Occurrence) (f : ℤ → Bool) (hf : f o.z.1 = true) (L R : Word) :
    inside f (L ++ o.z :: R) = inside f L ++ o.z :: inside f R := by
  simp [inside,hf]

private theorem wrap {X X' : Word} (U W : Word) (e : reorder X X') :
    reorder (U ++ X ++ W) (U ++ X' ++ W) := by
  induction e with
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  | rel _ _ h =>
    obtain ⟨P,Q,z,w,far,rfl,rfl⟩ := h
    exact .rel _ _ ⟨U ++ P,Q ++ W,z,w,far,by simp,by simp⟩

private theorem same_lists (ht : WordTransfer) {X Y : Word} {a : ℤ} {f : ℤ → Bool}
    (hf : f = least X a) (left : inside f X = inside f Y) (right : outside f X = outside f Y) :
    f = least Y a ∧ reorder X Y := by
  have mem (w : JarLetter) (Z : Word) : w ∈ inside f Z ++ outside f Z ↔ w ∈ Z := by
    cases e : f w.1 <;> simp [inside,outside,e]
  have hy : f = least Y a := hf.trans (least_same (fun w => by
    rw [← mem w X, ← mem w Y, left, right]) a)
  refine ⟨hy, ?_⟩
  have l := ht.partition f X (by rw [hf]; exact sep X a)
  have r := ht.partition f Y (by rw [hy]; exact sep Y a)
  rw [left,right] at l
  exact .trans _ _ _ l (.symm _ _ r)

-- L and R exclude the distinguished occurrence. The representative
-- keeps no information about numerical times in any slice.
private structure Ticket (pick : Picker) (J : Gap q) (o : Occurrence)
    (f : ℤ → Bool) (L R : Word) : Prop where
  picked : pick (ord J.U ++ (L ++ o.z :: R) ++ ord J.W) = some o
  rank : rankAt o.z.1 (ord J.U ++ L) = o.rank
  leastMask : f = least (L ++ o.z :: R) o.z.1
  maskEq : J.mask = mask q f
  mark : J.g = o.z.2
  wait : J.wait = o.wait
  left : J.A.map (loc q) = inside f (pre o L)
  right : J.D.map (loc q) = inside f (post o R)
  other : J.V.map (loc q) = outside f (L ++ o.z :: R)

variable {pick : Picker} {J K : Gap q} {o : Occurrence} {f : ℤ → Bool} {L R : Word}

private theorem Ticket.centered (c : Ticket pick J o f L R) : f o.z.1 = true := by
  rw [c.leastMask]
  exact center _ _

private theorem Ticket.move (c : Ticket pick J o f L R) (ht : WordTransfer)
    (inv : ∀ X Y, reorder X Y → pick X = pick Y) (h : J.ordinary T n b) :
    ∃ A B, ord (mid q n b T J.slice) = A ++ o.z :: B ∧ Ticket pick J o f A B := by
  let Y := mid q n b T J.slice
  obtain ⟨⟨_,_,hv⟩,he⟩ := h
  rw [c.maskEq] at he hv
  have i : inside f (ord Y) = inside f (L ++ o.z :: R) := by
    change keptLabels f Y = J.A ++ J.D at he
    rw [← (parts f Y).1, he, List.map_append, c.left,c.right,inside,inside,inside,
      ← List.filter_append,pre_post]
  have v : outside f (ord Y) = outside f (L ++ o.z :: R) := by
    change rest f Y = J.V at hv
    rw [← (parts f Y).2.1,hv,c.other]
  obtain ⟨fy,r⟩ := same_lists ht c.leastMask i.symm v.symm
  rw [focus o f c.centered] at i
  obtain ⟨A,B,e,hA,hB⟩ := filter_focus (H := ord Y) (f := fun z : JarLetter => f z.1) (A := inside f L) (z := o.z) (D := inside f R) i
  change inside f A = inside f L at hA
  change inside f B = inside f R at hB
  refine ⟨A,B,e, ?_,?_,?_,c.maskEq,c.mark,c.wait,?_,?_,?_⟩
  · rw [← e,← inv _ _ (wrap (ord J.U) (ord J.W) r),c.picked]
  · rw [rank_add,← rank_in c.centered A,hA,rank_in c.centered,← rank_add,c.rank]
  · rw [← e]; exact fy
  · rw [c.left]
    cases w : o.wait <;> simp only [pre,w,Bool.false_eq_true,↓reduceIte,inside,
      List.filter_append] <;> unfold inside at hA <;> rw [hA]
  · rw [c.right]
    cases w : o.wait <;> simp only [post,w,Bool.false_eq_true,↓reduceIte,inside,
      List.filter_cons] <;> unfold inside at hB <;> rw [hB]
  · rw [← e,v,c.other]

private theorem split_unique {A B P Q : Word} {z : JarLetter}
    (e : A ++ z :: B = P ++ z :: Q) (r : rankAt z.1 A = rankAt z.1 P) :
    A = P ∧ B = Q := by
  have force (V K : Word) (eq : z :: V = K ++ z :: Q) (h : rankAt z.1 K = 0) :
      K = [] := by
    cases K with
    | nil => rfl
    | cons w K =>
      have ew := (List.cons.inj eq).1
      simp [rankAt,← ew] at h
  rcases List.append_eq_append_iff.mp e with ⟨K,rfl,h⟩ | ⟨K,rfl,h⟩
  · rw [rank_add] at r
    have := force B K h (by omega)
    subst K
    simp_all
  · rw [rank_add] at r
    cases K with
    | nil => simp_all
    | cons w K =>
      have ew := (List.cons.inj h).1
      have : rankAt z.1 (w :: K) = 0 := by omega
      simp [rankAt,← ew] at this

private theorem locate (hw : WindowRecords.{0}) (hn : good n) (hT : 2 ≤ T)
    (hi : J.slice < ⌈(T : ℝ)⌉₊) (h : J.ordinary T n b)
    (e : ord (mid q n b T J.slice) = L ++ o.z :: R) :
    ord (win q n b 0 T) = (ord J.U ++ L) ++ o.z :: (R ++ ord J.W) ∧
    size q n b T J.slice ≤ (R ++ ord J.W).length ∧
    (R ++ ord J.W).length < size q n b T (J.slice+1) := by
  obtain ⟨⟨hu,hw',_⟩,_⟩ := h
  change high q n b T J.slice = J.U at hu
  change low q n b T J.slice = J.W at hw'
  rw [split_win hw q hn b hT hi,ord_add,ord_add,hu,hw',e,
    size_step hw q hn b T J.slice,e]
  simp [size,hw']; omega

private theorem unique (hw : WindowRecords.{0}) (hn : good n) (hT : 2 ≤ T)
    (ht : WordTransfer) (inv : ∀ X Y, reorder X Y → pick X = pick Y)
    (hj : J.ordinary T n b) (hk : K.ordinary T n b) (vj : J.valid T m) (vk : K.valid T m)
    {o' : Occurrence} {f' : ℤ → Bool} {L' R' : Word}
    (cj : Ticket pick J o f L R) (ck : Ticket pick K o' f' L' R') : J = K := by
  obtain ⟨A,B,ej,tj⟩ := cj.move ht inv hj
  obtain ⟨P,Q,ek,tk⟩ := ck.move ht inv hk
  obtain ⟨xj,lj,rj⟩ := locate hw hn hT vj.1 hj ej
  obtain ⟨xk,lk,rk⟩ := locate hw hn hT vk.1 hk ek
  have ep := xj.symm.trans xk
  have epick : o = o' := by
    apply Option.some.inj
    rw [← tj.picked,← tk.picked]
    apply congrArg pick
    simpa only [List.append_assoc,List.cons_append] using ep
  subst o'
  obtain ⟨left,right⟩ := split_unique ep (tj.rank.trans tk.rank.symm)
  have mono : Monotone (size q n b T) := by
    intro i j hij
    unfold size
    rw [extend hw q hn b T hij, ord_add,List.length_append]
    omega
  rw [right] at lj rj
  have eq := bin_unique mono lj rj lk rk
  obtain ⟨⟨ju,jw,jv⟩,_⟩ := hj
  obtain ⟨⟨ku,kw,kv⟩,_⟩ := hk
  rw [eq] at ju jw ej
  have u := ju.symm.trans ku
  have w := jw.symm.trans kw
  rw [u] at left
  rw [w] at right
  have ha := List.append_cancel_left left
  have hb := List.append_cancel_right right
  subst P Q
  have ef := tj.leastMask.trans tk.leastMask.symm
  subst f'
  have em := tj.maskEq.trans tk.maskEq.symm
  rw [eq,em] at jv
  have v := jv.symm.trans kv
  have l := (List.map_inj_right (loc_inj q)).mp (tj.left.trans tk.left.symm)
  have r := (List.map_inj_right (loc_inj q)).mp (tj.right.trans tk.right.symm)
  have g := tj.mark.trans tk.mark.symm
  have b' := tj.wait.trans tk.wait.symm
  cases J
  cases K
  rw [Gap.mk.injEq]
  exact ⟨eq,em,u,w,v,l,r,g,b'⟩

private abbrev added (q : ℕ) (E : List Mark) : Labels q := E.map fun g => (-1,g)

private theorem raw_add (X Z : Labels q) : raw (X ++ Z) = raw X ++ raw Z := List.map_append

private theorem raw_ord (X : Labels q) (h : ∀ x ∈ X, x.1 ≠ -1) :
    raw X = (X.map (loc q)).map ordinary := by
  unfold raw
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  rw [decode,ite_eq_right (h x hx)]
  rfl

private theorem raw_added (q : ℕ) (E : List Mark) :
    raw (added q E) = E.map (fun g => (none,g)) := by
  unfold raw added
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  exact (decode ((-1,x) : Ring.Letter (2*q+2))).trans (ite_eq_left rfl)

private theorem gain (hw : WindowRecords.{0}) (hn : good n) (hT : 2 ≤ T)
    (ht : WordTransfer) (R₀ : ℝ) (ok : ∀ X o, pick X = some o → usable d p R₀ X o)
    (v : J.valid T m) (c : Ticket pick J o f L R) (h : J.success T n b) :
    improves d p (jarBoxLaunches n b T q) := by
  let Y := mid q n b T J.slice
  obtain ⟨⟨hu,hw',hv⟩,he⟩ := h
  change high q n b T J.slice = J.U at hu
  change low q n b T J.slice = J.W at hw'
  rw [c.maskEq] at hv he
  change rest f Y = J.V at hv
  have hit : ∃ e : Mark, selected f Y = J.A ++ added q (LastChange.extras o.wait o.z.2 e) ++ J.D := by
    rw [c.wait,c.mark] at he
    cases t : o.wait with
    | false =>
      rw [t] at he
      exact ⟨o.z.2,by simpa [selected,Y,LastChange.extras,added] using he⟩
    | true =>
      rw [t] at he
      simp only [↓reduceIte] at he
      obtain ⟨e,h'⟩ := he
      exact ⟨e,by simpa [selected,Y,LastChange.extras,added] using h'⟩
  obtain ⟨e,eq⟩ := hit
  obtain ⟨_,_,A,B,hab,rank,near,pay⟩ := ok _ _ c.picked
  have full : (ord J.U ++ L) ++ o.z :: (R ++ ord J.W) = A ++ o.z :: B := by
    simpa only [List.append_assoc,List.cons_append] using hab
  obtain ⟨rfl,rfl⟩ := split_unique full (c.rank.trans rank.symm)
  let E := LastChange.extras o.wait o.z.2 e
  have cut : nearCut o.z.1 ((ord J.U ++ pre o L).foldl back (jarStart d p,0)).2 := by
    rw [← pre_outer]
    exact near
  have paid : improves d p ((ord J.U ++ pre o L).map ordinary ++ E.map (fun g => (none,g)) ++
      (post o R ++ ord J.W).map ordinary) := by
    rw [← pre_outer,← post_outer]
    exact pay e
  rw [all_raw q hn,split_win hw q hn b hT v.1,hu,hw',raw_add,raw_add]
  refine ht.transfer d p o.z.1 f (ord J.U) (pre o L) (post o R) (ord J.W) E
    (raw J.U) (raw Y) (raw J.W) ?_ ?_ cut paid (.refl _) (.refl _) ?_ ?_
  · refine ⟨o.z.2, ?_⟩
    rw [pre_post,focus o f c.centered]
    exact List.mem_append_right _ List.mem_cons_self
  · rw [pre_post,c.leastMask]
    exact sep _ _
  · have k := (parts f Y).2.1
    rw [hv,c.other] at k
    rw [pre_post,k]
    exact .refl _
  · have mem := v.2.2.1
    rw [← (parts f Y).2.2,eq,raw_add,raw_add,raw_added,
      raw_ord J.A (fun x hx => (mem x (List.mem_append_left _ hx)).2),
      raw_ord J.D (fun x hx => (mem x (List.mem_append_right _ hx)).2),c.left,c.right]

-- Membership in the family is a property of the finite record alone.
private def family (pick : Picker) (T : Time) (m q : ℕ) : Set (Gap q) :=
  {J | J.valid T m ∧ ∃ o f L R, Ticket pick J o f L R}

private theorem record (hw : WindowRecords.{0}) (hn : good n)
    (hi : i < ⌈(T : ℝ)⌉₊) (lists : goodLists n T m)
    (bound : |(o.z.1 : ℝ)| ≤ 402 * (T:ℝ) + 8) (sticky : o.wait = true → o.z.2.2 = true)
    (e : ord (mid q n b T i) = L ++ o.z :: R)
    (picked : pick (ord (high q n b T i) ++ (L ++ o.z :: R) ++ ord (low q n b T i)) = some o)
    (rank : rankAt o.z.1 (ord (high q n b T i) ++ L) = o.rank) :
    ∃ J ∈ family pick T m q, J.ordinary T n b := by
  let Y := mid q n b T i
  let f := least (L ++ o.z :: R) o.z.1
  have hf : f o.z.1 = true := center _ _
  have mem : o.z ∈ ord Y := by
    rw [show ord Y = _ from e]
    simp
  have len : (inside f (ord Y)).length ≤ m := by
    have k := small hw hn hi lists mem bound
    rw [show ord Y = _ from e] at k ⊢
    exact k
  have split := (parts f Y).1
  have ey : ord Y = L ++ o.z :: R := e
  rw [ey,focus o f hf] at split
  obtain ⟨P,S,ps,hP,hS⟩ := List.map_eq_append_iff.mp split
  obtain ⟨z,Q,rfl,hz,hQ⟩ := List.map_eq_cons_iff.mp hS
  let A := if o.wait then P ++ [z] else P
  let D := if o.wait then Q else z :: Q
  have ad : keptLabels f Y = A ++ D := by
    cases t : o.wait <;> simp [A,D,t,ps]
  have ha : A.map (loc q) = inside f (pre o L) := by
    cases t : o.wait with
    | false => simpa [A,pre,t] using hP
    | true =>
      simp only [A,pre,t,↓reduceIte,List.map_append,List.map_cons,List.map_nil,hP,hz]
      simp [inside,hf]
  have hd : D.map (loc q) = inside f (post o R) := by
    cases t : o.wait with
    | false =>
      simp only [D,post,t,Bool.false_eq_true,↓reduceIte,List.map_cons,hQ,hz]
      simp [inside,hf]
    | true => simpa [D,post,t] using hQ
  let J : Gap q := ⟨i,mask q f, high q n b T i,low q n b T i,rest f Y,A,D,o.z.2,o.wait⟩
  refine ⟨J,⟨?_,o,f,L,R,picked,rank,rfl,rfl,rfl,rfl,ha,hd,?_⟩,⟨rfl,rfl,rfl⟩,ad⟩
  · refine ⟨hi,ite_eq_left rfl,?_,?_,?_,?_⟩
    · intro x hx
      change x ∈ A ++ D at hx
      rw [← ad] at hx
      obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
      exact ⟨(List.mem_filter.mp h1).2,by simpa using h2⟩
    · intro x hx
      have h := (List.mem_filter.mp (show x ∈ rest f Y from hx)).2
      change mask q f x.1 = false
      simpa using h
    · have cnt := congrArg List.length (parts f Y).1
      rw [List.length_map,ad,List.length_append] at cnt
      exact cnt.trans_le len
    · have g : z.2 = o.z.2 := congrArg (fun w : JarLetter => w.2) hz
      have z' : z = (z.1,o.z.2) := Prod.ext rfl g
      change if o.wait then o.z.2.2 = true ∧ ∃ a M, A = M ++ [(a,o.z.2)]
        else ∃ a M, D = (a,o.z.2) :: M
      split
      · rename_i h
        exact ⟨sticky h,z.1,P,by rw [← z']; exact ite_eq_left h⟩
      · rename_i h
        exact ⟨z.1,Q,by rw [← z']; exact ite_eq_right h⟩
  · exact (parts f Y).2.1.trans (congrArg (outside f) ey)

private theorem cover_pick (hw : WindowRecords.{0}) (hn : good n) (hT : 2 ≤ T)
    (lists : goodLists n T m)
    (ok : ∀ X o, pick X = some o → usable d p (402 * (T:ℝ) + 8) X o)
    (chosen : pick (jarOrdinary (jarBoxLaunches n b T q)) = some o) :
    ∃ J ∈ family pick T m q, J.ordinary T n b := by
  rw [all_raw q hn] at chosen
  change pick (ord (win q n b 0 T)) = some o at chosen
  obtain ⟨bound,sticky,A,B,e,rank,_⟩ := ok _ _ chosen
  have zero : size q n b T 0 = 0 := by
    simp [size,low,slice_zero,win,windowWord,ord,raw,jarOrdinary]
  have last : B.length < size q n b T ⌈(T:ℝ)⌉₊ := by
    unfold size low
    rw [slice_last hT,e,List.length_append,List.length_cons]
    omega
  obtain ⟨i,hi,l,r⟩ := bin_exists zero last
  rw [size_step hw q hn b T i] at r
  rw [split_win hw q hn b hT hi, ord_add,ord_add] at e
  obtain ⟨L,R,ey,ea,eb⟩ := window_focus e l r
  rw [ea] at rank
  rw [split_win hw q hn b hT hi,ord_add,ord_add,ey] at chosen
  exact record hw hn hi lists bound sticky ey chosen rank

-- Convert precisely the C10 insertion to the predicate in C11d. The
-- support witness is terminal, so C11b controls its location directly.
private theorem from_change {X A D : Word} {z : JarLetter} {wait : Bool}
    (c : LastChange.Change d p X A D z wait)
    (supp : ∀ y : ℤ, jarSearch (jarStart d p) X y ≠ ⊥ → |(y : ℝ)| ≤ 401 * (T:ℝ) + 4) :
    ∃ o, usable d p (402 * (T:ℝ) + 8) X o := by
  obtain ⟨split,side,⟨y,h,hy⟩,cut,pay⟩ := c
  have bound : |(z.1 : ℝ)| ≤ 402 * (T:ℝ) + 8 := by
    have e : |(y : ℝ) - (z.1 : ℝ)| ≤ 4 := by exact_mod_cast hy
    have r := supp y h
    rw [abs_le] at e r ⊢
    have ht : (0 : ℝ) ≤ (T : ℝ) := T.2
    constructor <;> linarith only [r.1,r.2,e.1,e.2,ht]
  have erase (P Q : Word) (E : List Mark) :
      jarOrdinary (P.map ordinary ++ E.map (fun g => (none,g)) ++ Q.map ordinary) = P ++ Q := by
    have add (Y Z : List JarLaunch) : jarOrdinary (Y ++ Z) = jarOrdinary Y ++ jarOrdinary Z :=
      List.filterMap_append
    have keep (W : Word) : jarOrdinary (W.map ordinary) = W := by
      induction W with
      | nil => rfl
      | cons z W ih => exact congrArg (z :: ·) ih
    have del : jarOrdinary (E.map (fun g => (none,g))) = [] := by
      induction E with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [add,add,keep,del,keep,List.append_nil]
  have paid (e : Mark) : improves d p (A.map ordinary ++
      (LastChange.extras wait z.2 e).map (fun g => (none,g)) ++ D.map ordinary) := by
    unfold improves
    rw [erase,← split]
    exact pay e
  cases wait with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at side
    obtain ⟨V,rfl⟩ := side
    exact ⟨⟨z,rankAt z.1 A,false⟩,bound,by simp,A,V,split,rfl,cut,paid⟩
  | true =>
    simp only [↓reduceIte] at side
    obtain ⟨sticky,U,rfl⟩ := side
    exact ⟨⟨z,rankAt z.1 U,true⟩,bound,fun _ => sticky,U,D,by simpa using split,rfl,cut,paid⟩

end Select

open Select in
public theorem selectedFromChange : SelectedFromChange := by
  intro detect transfer choice change windows T hT d hd hdT p m
  obtain ⟨pick,inv,ok,complete⟩ := choice d p (402 * (T:ℝ) + 8)
  refine ⟨family pick T m, fun _ _ h => h.1, ?_⟩
  intro n hn b
  refine ⟨?_,?_,?_⟩
  · rintro q J ⟨vj,_,_,_,_,cj⟩ K ⟨vk,_,_,_,_,ck⟩ hj hk
    exact Select.unique windows hn hT transfer inv hj hk vj vk cj ck
  · intro tie meet lists
    filter_upwards [detect T hT d hd hdT p m n hn b tie meet lists] with q detected
    obtain ⟨_,h0,hD,supp⟩ := detected
    obtain ⟨A,D,z,wait,c⟩ := change d hd p _ _ h0 hD
    obtain ⟨o,picked⟩ := complete _ (from_change c supp)
    exact cover_pick windows hn hT lists ok picked
  · rintro q J ⟨v,_,_,_,_,c⟩ h
    exact Select.gain windows hn hT transfer _ ok v c h

end TetrominoDeposition.LineVariance.SelectedGain
