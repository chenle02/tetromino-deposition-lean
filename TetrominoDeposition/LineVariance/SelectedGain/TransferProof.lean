/- Le Chen. T:line-variance C11c, transport of a unit gain. Book, Chapter 13. -/
module

public import TetrominoDeposition.LineVariance.SelectedGain.TransferTarget

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace TetrominoDeposition.LineVariance.SelectedGain

open Graphical EveryJar Landing

-- Stable partition by adjacent exchanges.
private theorem partition_word (f : ℤ → Bool) (X : List JarLetter) (hs : separated f X) :
    reorder X (inside f X ++ outside f X) := by
  have front (z : JarLetter) {A B : List JarLetter} (h : reorder A B) :
      reorder (z :: A) (z :: B) := by
    induction h with
    | rel x y e =>
      obtain ⟨u,v,g,k,l,rfl,rfl⟩ := e
      exact .rel _ _ ⟨z :: u,v,g,k,l,rfl,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i j => exact .trans _ _ _ i j
  have slide (z : JarLetter) (A B : List JarLetter)
      (far : ∀ w ∈ A, 20 < |w.1 - z.1|) :
      reorder (z :: (A ++ B)) (A ++ z :: B) := by
    induction A with
    | nil => exact .refl _
    | cons w A ih =>
      have step : exchange (w :: z :: (A ++ B)) (z :: w :: (A ++ B)) :=
        ⟨[],A ++ B,w,z,far w List.mem_cons_self,rfl,rfl⟩
      exact .trans _ _ _ (.symm _ _ (.rel _ _ step))
        (front w (ih fun y hy => far y (List.mem_cons_of_mem _ hy)))
  induction X with
  | nil => exact .refl _
  | cons z X ih =>
    have e := front z (ih fun v hv w hw =>
      hs v (List.mem_cons_of_mem _ hv) w (List.mem_cons_of_mem _ hw))
    cases hz : f z.1 with
    | true => simpa [inside, outside, hz] using e
    | false =>
      have far (w : JarLetter) (hw : w ∈ inside f X) : 20 < |w.1 - z.1| := by
        obtain ⟨h1,h2⟩ := List.mem_filter.mp hw
        exact hs w (List.mem_cons_of_mem _ h1) z List.mem_cons_self h2 hz
      simpa [inside, outside, reorder, hz] using
        (Relation.EqvGen.trans _ _ _ e (slide z _ _ far))

-- Compare a block in all possible continuations, with fixed incoming state.
private abbrev liftO (W : List JarLetter) := W.map ordinary
private abbrev run (s : JarState) (Y : List JarLaunch) := Y.foldl jarRead s
private abbrev act (X : List JarLetter) (h : Profile ℕ) := X.foldr update h

private structure Same (s : JarState) (Y Z : List JarLaunch) : Prop where
  state : run s Y = run s Z
  plain : ∀ h, act (jarOrdinary Y) h = act (jarOrdinary Z) h
  line : ∀ h, act (jarLineWord s Y) h = act (jarLineWord s Z) h

private theorem line_append (s : JarState) (Y Z : List JarLaunch) :
    jarLineWord s (Y ++ Z) = jarLineWord s Y ++ jarLineWord (run s Y) Z := by
  induction Y generalizing s with
  | nil => rfl
  | cons z Y ih => simp only [List.cons_append, jarLineWord, ih, run, List.foldl_cons]

private theorem run_lift (s : JarState) (X : List JarLetter) :
    run s (liftO X) = X.foldl back s := by
  induction X generalizing s with
  | nil => rfl
  | cons z X ih => exact ih (back s z)

private theorem plain_lift (X : List JarLetter) : jarOrdinary (liftO X) = X := by
  induction X with
  | nil => rfl
  | cons z X ih => exact congrArg (z :: ·) ih

private theorem Same.refl (s : JarState) (Y : List JarLaunch) : Same s Y Y :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

private theorem Same.symm {s : JarState} {Y Z : List JarLaunch} (g : Same s Y Z) :
    Same s Z Y := ⟨g.state.symm, fun h => (g.plain h).symm, fun h => (g.line h).symm⟩

private theorem Same.trans {s : JarState} {Y Z V : List JarLaunch}
    (g : Same s Y Z) (k : Same s Z V) : Same s Y V :=
  ⟨g.state.trans k.state, fun h => (g.plain h).trans (k.plain h),
    fun h => (g.line h).trans (k.line h)⟩

private theorem Same.join {s : JarState} {Y Z V W : List JarLaunch}
    (g : Same s Y Z) (k : Same (run s Y) V W) : Same s (Y ++ V) (Z ++ W) := by
  constructor
  · simp only [run, List.foldl_append]
    rw [← show Y.foldl jarRead s = Z.foldl jarRead s from g.state]
    exact k.state
  · intro h
    simp only [jarOrdinary, List.filterMap_append, act, List.foldr_append]
    exact (congrArg (act (jarOrdinary Y)) (k.plain h)).trans (g.plain _)
  · intro h
    rw [line_append, line_append, ← g.state]
    simp only [act, List.foldr_append]
    exact (congrArg (act (jarLineWord s Y)) (k.line h)).trans (g.line _)

private theorem ordinary_pair (hl : LocalLetters) (s : JarState) (z w : JarLetter)
    (far : 20 < |z.1 - w.1|) :
    Same s [ordinary z, ordinary w] [ordinary w, ordinary z] := by
  obtain ⟨eq,cw,cz⟩ := hl.backward_swap z w far s
  refine ⟨eq, fun h => (hl.forward_swap z w (by omega) h).1, ?_⟩
  intro h
  change update (copySite s z, z.2) (update (copySite (back s z) w, w.2) h) =
    update (copySite s w, w.2) (update (copySite (back s w) z, z.2) h)
  rw [cw, cz]
  apply (hl.forward_swap _ _ _ h).1
  change 12 < |copySite s z - copySite s w|
  simp only [copySite, jarAssign]
  rw [lt_abs] at far ⊢
  split_ifs <;> omega

private theorem reorder_same (hl : LocalLetters) {X Y : List JarLetter}
    (e : reorder X Y) (s : JarState) : Same s (liftO X) (liftO Y) := by
  induction e with
  | refl => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel _ _ h =>
    obtain ⟨U,V,z,w,far,rfl,rfl⟩ := h
    simp only [liftO, List.map_append, List.map_cons]
    exact (Same.refl s (liftO U)).join ((ordinary_pair hl _ z w far).join (.refl _ (liftO V)))

private theorem extra_pair (hl : LocalLetters) (ho : JarOffsets) (hc : CutChoice)
    (s : JarState) (a : ℤ) (z : JarLetter) (g : Mark)
    (hk : nearCut a s.2) (far : 20 < |z.1 - a|) :
    Same s [ordinary z, (none,g)] [(none,g), ordinary z] := by
  have gap := hl.gap a s [z] (by simpa using far) (Or.inl hk) [z] [] rfl
  have eq : jarThreshold g (back s z).1 (back s z).2 = jarThreshold g s.1 s.2 := gap.2.2 g
  refine ⟨rfl, fun _ => rfl, ?_⟩
  intro h
  change update (copySite s z, z.2)
    (update (jarThreshold g (back s z).1 (back s z).2,g) h) =
    update (jarThreshold g s.1 s.2,g) (update (copySite s z, z.2) h)
  rw [eq]
  apply (hl.forward_swap _ _ _ h).1
  change 12 < |copySite s z - jarThreshold g s.1 s.2|
  have := (hc g s.2).1 s.1
  have wd : (width g : ℤ) ≤ 4 := by exact_mod_cast (ho g).2.1
  unfold nearCut at hk
  simp only [copySite, jarAssign]
  rw [lt_abs] at far ⊢
  split <;> omega

-- Move a masked letter left through a block of foreign ordinary letters.
private theorem cross (hl : LocalLetters) (ho : JarOffsets) (hc : CutChoice)
    (a : ℤ) (s : JarState) (F : List JarLetter) (y : JarLaunch)
    (far : ∀ z ∈ F, 20 < |z.1 - a|)
    (sep : ∀ b, y.1 = some b → ∀ z ∈ F, 20 < |z.1 - b|)
    (near : y.1 = none → nearCut a s.2) :
    Same s (liftO F ++ [y]) (y :: liftO F) := by
  induction F generalizing s with
  | nil => exact .refl _ _
  | cons z F ih =>
    have f := far z List.mem_cons_self
    have step : Same s [ordinary z,y] [y,ordinary z] := by
      rcases y with ⟨_ | b,g⟩
      · exact extra_pair hl ho hc s a z g (near rfl) f
      · exact ordinary_pair hl s z (b,g) (sep b rfl z List.mem_cons_self)
    have next : y.1 = none → nearCut a (back s z).2 := by
      intro he
      have eq : (back s z).2 = s.2 :=
        (hl.gap a s [z] (by simpa using f) (Or.inl (near he)) [z] [] rfl).1
      rw [eq]
      exact near he
    have k := ih (back s z) (fun w hw => far w (List.mem_cons_of_mem _ hw))
      (fun b e w hw => sep b e w (List.mem_cons_of_mem _ hw)) next
    exact ((Same.refl s [ordinary z]).join k).trans (step.join (.refl _ (liftO F)))

-- Safety is tested on the masked list, before inserting any foreign letters.
private def safe (a : ℤ) (s : JarState) (Y : List JarLaunch) : Prop :=
  ∀ U g V, Y = U ++ (none,g) :: V → nearCut a (run s U).2

private theorem safe_tail {a : ℤ} {s : JarState} {y : JarLaunch} {Y : List JarLaunch}
    (h : safe a s (y :: Y)) : safe a (jarRead s y) Y :=
  fun U g V e => h (y :: U) g V (by rw [e]; rfl)

private abbrev foreign (f : ℤ → Bool) (Y : List JarLaunch) :=
  outside f (jarOrdinary Y)

-- F holds foreign letters from the prefix, still in their original order.
private theorem sort_marked (hl : LocalLetters) (ho : JarOffsets) (hc : CutChoice)
    (a : ℤ) (f : ℤ → Bool) (s : JarState) (Y : List JarLaunch) (F : List JarLetter)
    (hs : safe a s (marked f Y))
    (far : ∀ z ∈ F ++ foreign f Y, 20 < |z.1 - a|)
    (sep : ∀ y ∈ marked f Y, ∀ b, y.1 = some b →
      ∀ z ∈ F ++ foreign f Y, 20 < |z.1 - b|) :
    Same s (liftO F ++ Y) (marked f Y ++ liftO (F ++ foreign f Y)) := by
  induction Y generalizing s F with
  | nil => simpa [marked, foreign, outside, jarOrdinary] using Same.refl s (liftO F)
  | cons y Y ih =>
    by_cases keep : y.1.elim true f = true
    · have h1 : marked f (y :: Y) = y :: marked f Y := by simp [marked, keep]
      have h2 : foreign f (y :: Y) = foreign f Y := by
        rcases y with ⟨_ | b,g⟩
        · rfl
        · change f b = true at keep
          simp [foreign, outside, jarOrdinary, keep]
      rw [h1] at hs sep ⊢
      rw [h2] at far sep ⊢
      have hn : y.1 = none → nearCut a s.2 := by
        intro h
        exact hs [] y.2 (marked f Y) (by cases y; simp_all only [List.nil_append])
      have move := cross hl ho hc a s F y (fun z hz => far z (List.mem_append_left _ hz))
        (fun b h z hz => sep y List.mem_cons_self b h z (List.mem_append_left _ hz)) hn
      have k := ih (jarRead s y) F (safe_tail hs) far
        (fun w hw => sep w (List.mem_cons_of_mem _ hw))
      have both := (move.join (.refl _ Y)).trans ((Same.refl s [y]).join k)
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using both
    · rcases y with ⟨_ | b,g⟩
      · exact (keep rfl).elim
      change ¬ f b = true at keep
      have h1 : marked f ((some b,g) :: Y) = marked f Y := by simp [marked, keep]
      have h2 : foreign f ((some b,g) :: Y) = (b,g) :: foreign f Y := by
        simp [foreign, outside, jarOrdinary, keep]
      rw [h1] at hs sep ⊢
      rw [h2] at far sep ⊢
      have k := ih s (F ++ [(b,g)]) hs
        (by simpa only [List.append_assoc, List.singleton_append] using far)
        (by simpa only [List.append_assoc, List.singleton_append] using sep)
      simpa only [liftO, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, ordinary] using k

private abbrev extra (E : List Mark) : List JarLaunch := E.map fun g => (none,g)
private abbrev block (L R : List JarLetter) (E : List Mark) := liftO L ++ extra E ++ liftO R

private theorem safe_block (s : JarState) (a : ℤ) (L R : List JarLetter) (E : List Mark)
    (near : nearCut a (L.foldl back s).2) : safe a s (block L R E) := by
  have consSafe (r : JarState) (z : JarLaunch) (Y : List JarLaunch)
      (h : z.1 = none → nearCut a r.2) (k : safe a (jarRead r z) Y) : safe a r (z :: Y) := by
    intro U g V e
    cases U
    · exact h (congrArg Prod.fst (List.cons.inj e).1)
    · rename_i w U
      rw [← (List.cons.inj e).1]
      exact k U g V (List.cons.inj e).2
  induction L generalizing s with
  | cons z L ih => exact consSafe s (ordinary z) (block L R E) (by simp [ordinary]) (ih _ near)
  | nil =>
    change nearCut a s.2 at near
    induction E with
    | cons g E ih => exact consSafe s (none,g) (extra E ++ liftO R) (fun _ => near) ih
    | nil =>
      change safe a s (liftO R)
      clear near
      induction R generalizing s with
      | nil => intro U g V h; cases U <;> cases h
      | cons z R ih => exact consSafe s (ordinary z) (liftO R) (by simp [ordinary]) (ih _)

private theorem block_parts (f : ℤ → Bool) (L R : List JarLetter) (E : List Mark) :
    marked f (block L R E) = block (inside f L) (inside f R) E ∧
    foreign f (block L R E) = outside f (L ++ R) := by
  have sel (A : List JarLetter) : marked f (liftO A) = liftO (inside f A) := by
    induction A with
    | nil => rfl
    | cons z A ih =>
      cases hz : f z.1 <;> simp [marked, liftO, inside, ordinary, hz] at ih ⊢ <;> exact ih
  have ex : marked f (extra E) = extra E ∧ jarOrdinary (extra E) = [] := by
    induction E with
    | nil => exact ⟨rfl,rfl⟩
    | cons g E ih => exact ⟨congrArg ((none,g) :: ·) ih.1,ih.2⟩
  have m (X Y : List JarLaunch) : marked f (X ++ Y) = marked f X ++ marked f Y :=
    List.filter_append X Y
  have o (X Y : List JarLaunch) : jarOrdinary (X ++ Y) = jarOrdinary X ++ jarOrdinary Y :=
    List.filterMap_append
  simp only [foreign, block, m, o, sel, plain_lift, ex.1, ex.2, List.append_nil, and_self]

private theorem reorder_perm {X Y : List JarLetter} (h : reorder X Y) : X.Perm Y := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel _ _ e =>
    obtain ⟨U,V,z,w,_,rfl,rfl⟩ := e
    exact (List.Perm.swap w z V).append_left U

-- Compare both slices with their stable partitions. The cut bound on
-- the original split gives the same bound on the masked split.
private theorem middle (hl : LocalLetters) (ho : JarOffsets) (hc : CutChoice)
    (a : ℤ) (f : ℤ → Bool) (s : JarState) (L R : List JarLetter) (E : List Mark)
    (Y : List JarLaunch) (ha : ∃ g : Mark, (a,g) ∈ inside f (L ++ R))
    (hs : separated f (L ++ R)) (hk : nearCut a (L.foldl back s).2)
    (hv : reorder (outside f (L ++ R)) (foreign f Y))
    (hy : marked f Y = block (inside f L) (inside f R) E) :
    Same s (block L R E) Y := by
  have apart (w : JarLetter) (hw : w ∈ inside f (L ++ R))
      (z : JarLetter) (hz : z ∈ outside f (L ++ R)) : 20 < |z.1 - w.1| := by
    rw [abs_sub_comm]
    obtain ⟨i,j⟩ := List.mem_filter.mp hw
    obtain ⟨k,l⟩ := List.mem_filter.mp hz
    exact hs w i z k j (by simpa using l)
  obtain ⟨g,hg⟩ := ha
  have far := apart (a,g) hg
  have near : nearCut a ((inside f L).foldl back s).2 := by
    have part := partition_word f L (fun z hz w hw =>
      hs z (List.mem_append_left _ hz) w (List.mem_append_left _ hw))
    have eq := (reorder_same hl part s).state
    rw [run_lift, run_lift, List.foldl_append] at eq
    rw [eq] at hk
    have hf : ∀ z ∈ outside f L, 20 < |z.1 - a| := by
      intro z hz
      apply far z
      unfold outside
      rw [List.filter_append]
      exact List.mem_append_left _ hz
    have k := hl.gap a ((inside f L).foldl back s) (outside f L) hf (Or.inr hk)
      (outside f L) [] (List.append_nil _).symm
    rw [k.1] at hk
    exact hk
  let M := block (inside f L) (inside f R) E
  have sort (Z : List JarLaunch) (e : marked f Z = M)
      (r : reorder (outside f (L ++ R)) (foreign f Z)) :
      Same s Z (M ++ liftO (foreign f Z)) := by
    rw [← e]
    have hz : safe a s (marked f Z) := e.symm ▸ safe_block s a _ _ E near
    apply sort_marked hl ho hc a f s Z [] hz
    · exact fun z h => far z ((reorder_perm r).mem_iff.mpr h)
    intro y h b hb z m
    rw [e] at h
    have hw : (b,y.2) ∈ inside f (L ++ R) := by
      rcases y with ⟨_ | i,k⟩
      · cases hb
      change some i = some b at hb
      have eq := Option.some.inj hb
      subst b
      simp only [M, block, List.mem_append, liftO, extra, List.mem_map, ordinary,
        Prod.mk.injEq, Option.some.injEq, reduceCtorEq, false_and] at h
      rw [inside,List.filter_append]
      rcases h with ((⟨w,hw,e1,e2⟩ | ⟨_,_,hfalse⟩) | ⟨w,hw,e1,e2⟩)
      · exact List.mem_append_left _ (show (i,k) ∈ inside f L from (Prod.ext e1 e2 : w = (i,k)) ▸ hw)
      · exact hfalse.elim
      · exact List.mem_append_right _ (show (i,k) ∈ inside f R from (Prod.ext e1 e2 : w = (i,k)) ▸ hw)
    exact apart _ hw z ((reorder_perm r).mem_iff.mpr m)
  obtain ⟨i,j⟩ := block_parts f L R E
  have rr : reorder (outside f (L ++ R)) (foreign f (block L R E)) := by
    rw [j]
    exact .refl _
  have left := sort (block L R E) i rr
  rw [j] at left
  exact left.trans (((Same.refl s M).join (reorder_same hl hv _)).trans (sort Y hy hv).symm)

private theorem Same.gain {d p : ℤ} {Y Z : List JarLaunch}
    (e : Same (jarStart d p,0) Y Z) (h : improves d p Y) : improves d p Z := by
  have flat (X : List JarLetter) : jarWordHeight X = act X 0 := by
    induction X with
    | nil => rfl
    | cons z X ih =>
      change update z (jarWordHeight X) = update z (act X 0)
      rw [ih]
  unfold improves jarTop at h ⊢
  simp only [flat] at h ⊢
  rw [e.plain, e.line] at h
  exact h

-- The ordinary state ignores extras. Deleting them just extracts a
-- sublist of reassigned letters, including in the presence of a suffix.
private theorem erase_out (s : JarState) (Y : List JarLaunch) :
    run s (liftO (jarOrdinary Y)) = run s Y ∧
    (jarLineWord s (liftO (jarOrdinary Y))).Sublist (jarLineWord s Y) := by
  induction Y generalizing s with
  | nil => exact ⟨rfl,.slnil⟩
  | cons z Y ih =>
    rcases z with ⟨_ | i,g⟩
    · exact ⟨(ih s).1, .cons _ (ih s).2⟩
    · have k := ih (back s (i,g))
      exact ⟨k.1,.cons_cons _ k.2⟩

private theorem top_mono (hg : JarWordGain) (d p : ℤ) {U V : List JarLetter}
    (e : U.Sublist V) : jarTop d p U ≤ jarTop d p V := by
  have sub (P Q : JarBoard) (le : P ≤ Q) : jarSearch P U ≤ jarSearch Q V := by
    induction e generalizing P Q with
    | slnil => exact le
    | cons z h ih =>
      exact ih P (jarSpread z.2 Q z.1) (fun y => (le y).trans (le_max_left _ _))
    | cons_cons z h ih =>
      apply ih (jarSpread z.2 P z.1) (jarSpread z.2 Q z.1)
      intro y
      refine max_le_max (le y) ?_
      unfold jarOffer
      split
      · refine add_le_add ?_ le_rfl
        apply Finset.sup_le
        intro j hj
        exact (add_le_add (le _) le_rfl).trans (Finset.le_sup (f := fun i =>
          Q (z.1 + i) + (jarPeak z.2 i : WithBot ℤ)) hj)
      · exact le_rfl
  obtain ⟨x,hx⟩ := (hg.1 d p U).1
  apply WithBot.coe_le_coe.mp
  rw [← hx]
  exact (sub _ _ le_rfl x).trans ((hg.1 d p V).2 ⟨x,rfl⟩)

private theorem restore (hg : JarWordGain) (d p : ℤ) (U Y W : List JarLaunch)
    (h : improves d p (liftO (jarOrdinary U) ++ Y ++ liftO (jarOrdinary W))) :
    improves d p (U ++ Y ++ W) := by
  let s : JarState := (jarStart d p,0)
  have sub : (jarLineWord s (liftO (jarOrdinary U) ++ Y ++ liftO (jarOrdinary W))).Sublist
      (jarLineWord s (U ++ Y ++ W)) := by
    rw [List.append_assoc, List.append_assoc, line_append, line_append s U, (erase_out s U).1]
    apply (erase_out s U).2.append
    rw [line_append, line_append _ Y W]
    exact (List.Sublist.refl _).append (erase_out _ W).2
  have o (X Z : List JarLaunch) : jarOrdinary (X ++ Z) = jarOrdinary X ++ jarOrdinary Z :=
    List.filterMap_append
  unfold improves at h ⊢
  simp only [o, plain_lift] at h ⊢
  exact h.trans (top_mono hg _ _ sub)

public theorem transferFromLocal : TransferFromLocal := by
  intro hl ho hc hg
  refine ⟨partition_word, ?_⟩
  intro d p a f U L R W E U' Y W' ha hs hk h hu hw hv hy
  let s : JarState := (jarStart d p,0)
  have near : nearCut a (L.foldl back (run s (liftO U))).2 := by
    rw [run_lift]
    rw [List.foldl_append] at hk
    exact hk
  have center := middle hl ho hc a f _ L R E Y ha hs near hv hy
  have full : Same s (liftO U ++ block L R E ++ liftO W)
      (liftO (jarOrdinary U') ++ Y ++ liftO (jarOrdinary W')) :=
    ((reorder_same hl hu s).join center).join (reorder_same hl hw _)
  apply restore hg
  apply full.gain
  simpa only [liftO, block, extra, List.map_append, List.append_assoc] using h

end TetrominoDeposition.LineVariance.SelectedGain
