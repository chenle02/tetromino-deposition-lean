/-
Le Chen. T:sh-order, SQ1 unit Q1, part L6 on finite words: the record of a word around its
first common ring, and the gain when one extra ring follows that ring in its component. Book,
Chapter 20. The records are those of Cell.windowGain; only the reward and the number of extra
rings differ.
-/
module
public import TetrominoDeposition.Sh.RingSwap
public import TetrominoDeposition.Cell.WindowGainClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Sh.RingTurn

open Graphical Cell MoveSearch
open Cell.Competition (Race Letter Launch rows separatedRows opposite rows_mem rows_union rows_size
  rows_focus leastRows in_least least_self least_sep least_same keepOrdinary keep_add keep_letter
  liftWord lift_keep GapTag GapTag.hit GapTag.part GapTag.inside GapTag.normal GapTag.center
  filter_focus takePart retains take_ordinary runPair)

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {v b : ℝ} {r m : ℕ} {d : ℤ} {L : ℕ}

/-- The price of y exceeds the value at 0 by a positive amount below 1/2. -/
def priceWindow (y : ℤ) (v b : ℝ) (A : List Letter) : Prop :=
  let H := A.foldr (readRow 1) (tiltLine v)
  H 0 < H y - v*y + b ∧ H y - v*y + b < H 0 + 1/2

/-- The first common ring is in the middle word, within distance r of
zero, in a separated part with at most m ordinary rings. -/
def shortJoin (y : ℤ) (v : ℝ) (r m : ℕ) (U V W : List Launch) : Prop :=
  ∃ A z D, keepOrdinary V = A ++ z::D ∧
    joins y v (keepOrdinary U ++ A) z (D ++ keepOrdinary W) ∧ |z.1| ≤ r ∧
    ∃ p : ℤ → Bool, p z.1 = true ∧ separatedRows p (keepOrdinary V) ∧
      (rows p (keepOrdinary V)).length ≤ m

def halfGain (d : ℤ) (L : ℕ) (y : ℤ) (v b : ℝ) (W : List Launch) : Prop :=
  1/2 ≤ gain 1 d L y v b W

def fits (J : GapTag) (y : ℤ) (v b : ℝ) (r m : ℕ) : Prop :=
  J.inside.length ≤ m ∧ |J.z.1| ≤ r ∧
  priceWindow y v b (keepOrdinary J.U ++ J.normal ++ keepOrdinary J.W) ∧
  joins y v (keepOrdinary J.U ++ J.A) J.z (J.D ++ J.V ++ keepOrdinary J.W)

lemma sorted_view (hy : 1 ≤ y) (U W : List Letter) {X : List Letter}
    (he : X = A ++ z::D) (hp : p z.1 = true) (hs : separatedRows p X) :
    let V := rows (opposite p) X
    let K := rows p X ++ V
    (priceWindow y v b (U ++ X ++ W) ↔ priceWindow y v b (U ++ K ++ W)) ∧
    (joins y v (U ++ A) z (D ++ W) ↔
      joins y v (U ++ rows p A) z (rows p D ++ V ++ W)) := by
  intro V K
  have hv : V = rows (opposite p) (A ++ D) := by dsimp only [V]; rw [he,(rows_focus hp A D).2]
  refine ⟨?_,by rw [hv]; exact sorted_first hy hp (he ▸ hs) U W v⟩
  unfold priceWindow
  rw [(((SameAction.refl U).append (sort_parts hs)).append (.refl W)).read]

lemma record_cover (hy : 1 ≤ y)
    (hr : priceWindow y v b (keepOrdinary U ++ keepOrdinary X ++ keepOrdinary W))
    (ht : shortJoin y v r m U X W) :
    ∃ J : GapTag, fits J y v b r m ∧ U = J.U ∧ W = J.W ∧ J.hit X := by
  obtain ⟨A,z,D,he,hg,hz,p,hp,hs,hl⟩ := ht
  let q := leastRows (keepOrdinary X) z.1
  have hq : q z.1 = true := least_self _ _
  have hsz := (rows_size (p:=q) (q:=p)
    (fun _ h => in_least.mp h p hp hs) (keepOrdinary X)).trans hl
  let J : GapTag := ⟨U,W,rows q A,z,rows q D,rows (opposite q) (keepOrdinary X)⟩
  have hi : rows q (keepOrdinary X) = J.inside := by rw [he]; exact (rows_focus hq A D).1
  have hn : rows q (keepOrdinary X) ++ rows (opposite q) (keepOrdinary X) = J.normal :=
    congrArg (· ++ J.V) hi
  have hj : J.part = q := by
    apply least_same
    intro w
    rw [← hn]
    exact rows_union _ _ _
  obtain ⟨hx,hx'⟩ := sorted_view (v:=v) (b:=b) hy (keepOrdinary U) (keepOrdinary W) he hq
    (least_sep _ _)
  refine ⟨J,⟨by rw [← hi]; exact hsz,hz,?_,hx'.mp hg⟩,rfl,rfl,?_⟩
  · have ht := hx.mp hr
    rw [hn] at ht
    exact ht
  · rw [GapTag.hit,hj]
    exact ⟨hi,rfl⟩

variable {J K : GapTag}

lemma record_view (h : J.hit X) (hy : 1 ≤ y) (g : fits J y v b r m)
    (he : keepOrdinary X = A ++ J.z::D) (ha : rows J.part A = J.A)
    (hd : rows J.part D = J.D) :
    priceWindow y v b (keepOrdinary J.U ++ keepOrdinary X ++ keepOrdinary J.W) ∧
    joins y v (keepOrdinary J.U ++ A) J.z (D ++ keepOrdinary J.W) := by
  obtain ⟨hr,hg⟩ := sorted_view (b:=b) (v:=v) hy (keepOrdinary J.U) (keepOrdinary J.W) he
    J.center h.sep
  rw [h.1,h.2] at hr
  rw [ha,hd,h.2] at hg
  exact ⟨hr.mpr g.2.2.1,hg.mpr g.2.2.2⟩

lemma record_split (h : J.hit X) (hy : 1 ≤ y) (g : fits J y v b r m) :
    ∃ A D, keepOrdinary X = A ++ J.z::D ∧ rows J.part A = J.A ∧ rows J.part D = J.D ∧
      priceWindow y v b (keepOrdinary J.U ++ keepOrdinary X ++ keepOrdinary J.W) ∧
      joins y v (keepOrdinary J.U ++ A) J.z (D ++ keepOrdinary J.W) := by
  obtain ⟨A,D,he,ha,hd⟩ := filter_focus (f:=fun z : Letter => J.part z.1)
    (A:=J.A) (z:=J.z) (D:=J.D) (H:=keepOrdinary X) h.1
  exact ⟨A,D,he,ha,hd,record_view h hy g he ha hd⟩

lemma record_event (h : J.hit X) (hy : 1 ≤ y) (g : fits J y v b r m) :
    priceWindow y v b (keepOrdinary J.U ++ keepOrdinary X ++ keepOrdinary J.W) ∧
      shortJoin y v r m J.U X J.W := by
  obtain ⟨A,D,he,_,_,hr,hg⟩ := record_split h hy g
  exact ⟨hr,A,J.z,D,he,hg,g.2.1,J.part,J.center,h.sep,by rw [h.1]; exact g.1⟩

lemma record_unique (h : J.hit X) (h' : K.hit X) (hy : 1 ≤ y)
    (g : fits J y v b r m) (g' : fits K y v b r m) (hu : J.U = K.U) (hw : J.W = K.W) :
    J = K := by
  obtain ⟨A,D,he,ha,hd,_,ht⟩ := record_split h hy g
  obtain ⟨F,G,hf,ha',hd',_,ht'⟩ := record_split h' hy g'
  rw [hu,hw] at ht
  obtain ⟨hA,hz,hD⟩ := ht.unique ht' (by
    simpa only [List.append_assoc,List.cons_append] using
      congrArg (fun H => keepOrdinary K.U ++ H ++ keepOrdinary K.W) (he.symm.trans hf))
  have eA := List.append_cancel_left hA
  have eD := List.append_cancel_right hD
  have hp : J.part = K.part := by rw [h.part_eq,h'.part_eq,hz]
  have a : J.A = K.A := by rw [← ha,← ha',hp,eA]
  have d : J.D = K.D := by rw [← hd,← hd',hp,eD]
  have v : J.V = K.V := by rw [← h.2,← h'.2,hp]
  cases J
  cases K
  rw [GapTag.mk.injEq]
  exact ⟨hu,hw,a,hz,d,v⟩

/-! ### One extra ring -/

/-- The word of the record with one extra ring just after z in its component. -/
def oneMore (J : GapTag) (X : List Launch) : Prop :=
  takePart J.part X = liftWord (J.A ++ [J.z]) ++ (none,true)::liftWord J.D ∧
  rows (opposite J.part) (keepOrdinary X) = J.V

lemma more_hit (h : oneMore J X) : J.hit X := by
  obtain ⟨he,hv⟩ := h
  refine ⟨?_,hv⟩
  rw [← take_ordinary,he,keep_add,lift_keep]
  change J.A ++ [J.z] ++ keepOrdinary (liftWord J.D) = J.inside
  rw [lift_keep,List.append_assoc,List.singleton_append]
  rfl

lemma more_gain (h : oneMore J X) (hy : 1 ≤ y) (hv : 0 ≤ v) (g : fits J y v b r m)
    (hd : d + 1 + r ≤ 0) (hd' : (r:ℤ) + 2 ≤ d+L) :
    halfGain d L y v b (J.U ++ X ++ J.W) := by
  have he := h.1
  rw [liftWord,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append] at he
  obtain ⟨R,S,rfl,hr,hs⟩ := filter_focus he
  obtain ⟨E,T,rfl,hE,_,hT⟩ := List.filter_eq_cons_iff.mp hs
  have hE' : takePart J.part E = [] := List.filter_eq_nil_iff.mpr hE
  have ha : rows J.part (keepOrdinary R) = J.A := by
    rw [← take_ordinary,show takePart J.part R = _ from hr]
    exact lift_keep _
  have hk : rows J.part (keepOrdinary (E ++ (none,true)::T)) = J.D := by
    rw [← take_ordinary,show takePart J.part (E ++ (none,true)::T) = _ from hs]
    exact lift_keep _
  have eX : keepOrdinary (R ++ (some J.z.1,J.z.2)::(E ++ (none,true)::T)) =
      keepOrdinary R ++ J.z::keepOrdinary (E ++ (none,true)::T) := by
    rw [keep_add,keep_letter J.z]
  have hh := more_hit h
  obtain ⟨hw,hj⟩ := record_view hh hy g eX ha hk
  have sep := hh.sep
  rw [eX] at sep
  have hq : ∀ u ∈ E, ∀ j, u.1 = some j → J.z.1+2 < j ∨ j+2 < J.z.1 := by
    rintro ⟨_|l,e⟩ hu j hj
    · simp at hj
    · obtain rfl : l = j := by simpa using hj
      have hp : ¬ J.part l = true := hE _ hu
      have hm : (l,e) ∈ keepOrdinary (E ++ (none,true)::T) :=
        List.mem_filterMap.mpr ⟨(some l,e),by simp [hu],rfl⟩
      exact sep J.z (by simp) (l,e) (by simp [hm]) (by rw [J.center]; exact fun q => hp q.symm)
  have hz := abs_le.mp g.2.1
  have eW : J.U ++ (R ++ (some J.z.1,J.z.2)::(E ++ (none,true)::T)) ++ J.W =
      (J.U ++ R) ++ (some J.z.1,J.z.2)::(E ++ (none,true)::(T ++ J.W)) := by simp
  have hf := ring_gain (i := J.z.1) (e := J.z.2) (d := d) (L := L) hy hv b (J.U ++ R) E
    (T ++ J.W) (by
      have e₁ : keepOrdinary (E ++ (none,true)::(T ++ J.W)) =
          keepOrdinary (E ++ (none,true)::T) ++ keepOrdinary J.W := by
        rw [← keep_add]; simp
      rw [keep_add,e₁]
      exact hj) hq (by omega) (by omega)
  rw [← eW] at hf
  dsimp only at hf
  rw [← keep_add,← keep_add] at hw
  obtain ⟨h₁,h₂⟩ := hw
  have k := hf h₁ (by linarith)
  unfold halfGain gain
  have e : priced 1 y v b (keepOrdinary (J.U ++
      (R ++ (some J.z.1,J.z.2)::(E ++ (none,true)::T)) ++ J.W)) =
      (keepOrdinary (J.U ++ (R ++ (some J.z.1,J.z.2)::(E ++ (none,true)::T)) ++ J.W)).foldr
        (readRow 1) (tiltLine v) y - v*y + b := max_eq_right h₁.le
  rw [e]
  linarith

end TetrominoDeposition.Sh.RingTurn
