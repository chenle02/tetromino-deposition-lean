/- Le Chen. T:line-variance (c). Signed first step and counting stays in each open gap. -/
module

public import TetrominoDeposition.EveryJar.RepeatAccept

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function

namespace TetrominoDeposition.EveryJar.Repeat

open Graphical Cell Cell.Retention

variable {O A D : JarHistory} {t u s T : Time} {y a x : ℤ} {g : Mark} {f e : Bool}
  {p : Key} {l : List (Key × ℤ)} {w : Set Time}

variable {E : Bits} {Λ : Finset ℤ} {c : ℤ} {r : Time}

lemma gap_bound (ho : good O.1) (hw : ∀ v ∈ w, v ≤ t)
    (ht : jarTrace O.1 O.2 t y w l x) (hv : r ∈ w) (hc : cover O.1 O.2 y r) :
    r ≤ jarGapStart O t l := by
  obtain ⟨a,g,hf,hj⟩ := hc
  obtain ⟨q,hq,he,-,-⟩ := visible_index ho.1 hw hv hf hj
  cases l with
  | nil => rw [jarTrace] at ht; exact (ht.2 q hq).elim
  | cons z l =>
    rw [jarTrace] at ht
    exact he.symm.le.trans (ht.1.2 q hq)

lemma gap_lt (hu : 0 < u) (ht : jarTrace O.1 O.2 t y (Ioo 0 u) l x) :
    jarGapStart O t l < u := by
  cases l with
  | nil => exact hu
  | cons z l => rw [jarTrace] at ht; exact ht.1.1.2.1.2

/-- The winning reader is constant throughout the preceding open gap.
The other inputs may rise between the match and the original launch. -/
lemma eligible_gap (rule : JarParentRule) (paths : JarParentPaths) (ho : good O.1)
    (hu : u ≤ t) (hc : c = jarOffset g (shift a (V O false u)))
    (ht : jarTrace O.1 O.2 t (a+c) (Ioo 0 u) l 0)
    (hr : r ∈ Ioo (jarGapStart O t l) u) :
    jarEligible O r a g = true := by
  have eq := quiet paths ho (y := a+c) (f := false) (t := r) (e := false) (s := u)
    (fun v cov => ⟨fun h => ⟨h.1,h.2.trans hr.2⟩, fun h => ⟨h.1,
      (gap_bound ho (w := Ioo 0 u) (fun _ hv => hv.2.le.trans hu) ht h cov).trans_lt hr.1⟩⟩)
  let H := shift a (V O false r)
  let K := shift a (V O false u)
  have same : H (jarOffset g K) = K (jarOffset g K) := by
    change c = jarOffset g K at hc
    rw [← hc]
    change V O false r (c+a) = V O false u (c+a)
    rw [add_comm c a]
    exact eq.1
  have win := winner rule (H := H) (K := K) (g := g)
    (fun _ _ => mono ho (Ioo_subset_Ioo_right hr.2.le)) same
  have he : jarInput O r a g = a+c := congrArg (a + ·) (win.trans hc.symm)
  apply decide_eq_true
  rw [he]
  exact eq.2.trans (origin paths ho (f := false) hu ht)

lemma match_spec {j : ℕ} (hd : good D.1) (hj : j ∈ jarMatchesAt O D E t p l) :
    let r := stamp D.1 t (p.1,j)
    j < D.1 p.1 t ∧ r ∈ Ioo (jarGapStart O t l) (stamp O.1 t p) ∧
      fires D.1 D.2 p.1 r (O.2 p) ∧ E (slotAt D.1 p.1 r) = true := by
  obtain ⟨hm,hr,hg,he⟩ := Finset.mem_filter.mp hj
  have hi := Finset.mem_range.mp hm
  obtain ⟨hf,eq⟩ := arrival_spec hd.1 hi
  refine ⟨hi,hr,⟨hf,?_⟩,?_⟩
  · change D.2 (p.1,leftLim (D.1 p.1) (arrival D.1 p.1 t j)) = O.2 p
    rwa [eq]
  · change E (p.1,leftLim (D.1 p.1) (arrival D.1 p.1 t j)) = true
    rwa [eq]

lemma all_fire (rule : JarParentRule) (paths : JarParentPaths) (acc : Accepts Λ T O D E A)
    (ht : t ≤ T) (ha : p.1 ∈ Λ) (hu : stamp O.1 t p ≤ t)
    (hc : c = jarOffset (O.2 p) (shift p.1 (V O false (stamp O.1 t p))))
    (tail : jarTrace O.1 O.2 t (p.1+c) (Ioo 0 (stamp O.1 t p)) l 0) :
    ∀ j ∈ jarMatchesAt O D E t p l, fires A.1 A.2 p.1 (stamp D.1 t (p.1,j)) (O.2 p) := by
  intro j hj
  obtain ⟨-,hr,hf,hb⟩ := match_spec acc.rejected hj
  exact acc.accept _ ha _ ⟨hf.1.1,hr.2.le.trans (hu.trans ht)⟩ _ hf hb
    (eligible_gap rule paths acc.ext.old hu hc tail hr)

lemma take_step (ha : good A.1) (hr : s < r) (hf : fires A.1 A.2 a r g)
    (hit : y-a ∈ footprint g) (hc : c ∈ readers g) :
    (V A true s (a+c) : ℤ) + weight g (y-a) c ≤ V A true r y := by
  rw [launch ha hf hit]
  have h := (raise_max g (y-a) (shift a (V A false r))).2 _ hc
  change (V A false r (c+a) : ℤ) + _ ≤ _ at h
  rw [add_comm c a] at h
  have le := mono ha (y := a+c) (s := s) (e := true) (t := r) (f := false)
    (fun _ hv => ⟨hv.1,hv.2.trans_lt hr⟩)
  exact le_trans (add_le_add_left (Int.ofNat_le.mpr le) _) h

lemma stay (reward : JarReward) (ha : good A.1) (hr : s < r) (hf : fires A.1 A.2 a r g)
    (hit : y-a ∈ footprint g) : V A true s y < V A true r y := by
  obtain ⟨hc,hw⟩ := (reward g).1 _ hit _ hit (by simp)
  have b := take_step ha hr hf hit hc
  rw [add_sub_cancel] at b
  omega

/-- Use the height after each match as its distinct integer label. Every
label is above the signed offer and strictly below the final output. -/
lemma labels (reward : JarReward) (ha : good A.1) (hd : good D.1)
    (fire : fires A.1 A.2 p.1 (stamp O.1 t p) (O.2 p))
    (hit : y-p.1 ∈ footprint (O.2 p)) (hc : c ∈ readers (O.2 p))
    (lt : jarGapStart O t l < stamp O.1 t p)
    (used : ∀ j ∈ jarMatchesAt O D E t p l, fires A.1 A.2 p.1 (stamp D.1 t (p.1,j)) (O.2 p)) :
    (V A true (jarGapStart O t l) (p.1+c) : ℤ) + weight (O.2 p) (y-p.1) c +
      (jarMatchesAt O D E t p l).card ≤ V A true (stamp O.1 t p) y := by
  let F := jarMatchesAt O D E t p l
  let b := (V A true (jarGapStart O t l) (p.1+c) : ℤ) + weight (O.2 p) (y-p.1) c
  let d := (V A true (stamp O.1 t p) y : ℤ)
  let R (j : ℕ) := stamp D.1 t (p.1,j)
  let H (j : ℕ) := (V A true (R j) y : ℤ)
  have le : b ≤ d := take_step ha lt fire hit hc
  have inj : (F : Set ℕ).InjOn H := by
    intro i hi j hj eq
    rcases lt_trichotomy (R i) (R j) with h|h|h
    · exact (Int.ofNat_lt.mpr (stay reward ha h (used j hj) hit)).ne eq |>.elim
    · exact congrArg Prod.snd (stamp_injective hd.1 (p := (p.1,i)) (q := (p.1,j))
        (match_spec hd hi).1 (match_spec hd hj).1 h)
    · exact (Int.ofNat_lt.mpr (stay reward ha h (used i hi) hit)).ne eq.symm |>.elim
  have card : F.card ≤ (Finset.Ico b d).card := by
    refine Finset.card_le_card_of_injOn H ?_ inj
    intro j hj
    have hr := (match_spec hd hj).2.1
    exact Finset.mem_Ico.mpr ⟨take_step ha hr.1 (used j hj) hit hc,
      Int.ofNat_lt.mpr (stay reward ha hr.2 fire hit)⟩
  rw [Int.card_Ico] at card
  change b + (F.card : ℤ) ≤ d
  omega

def Used (O D : JarHistory) (E : Bits) (A : JarHistory) (t : Time) (l : List (Key × ℤ)) :=
  ∀ pre p c tail, l = pre ++ (p,c) :: tail → ∀ j ∈ jarMatchesAt O D E t p tail,
    fires A.1 A.2 p.1 (stamp D.1 t (p.1,j)) (O.2 p)

/-- At a recursive call the upper time is open. Bound the accelerated
height already at the last ordinary cover, before moving up the list. -/
lemma trace_gain (reward : JarReward) (rule : JarParentRule) (paths : JarParentPaths)
    (acc : Accepts Λ T O D E A) (ht : t ≤ T) (hs : s ≤ t)
    (tr : jarTrace O.1 O.2 t y (jarWindow f s) l 0)
    (inside : ∀ z ∈ l, z.1.1 ∈ Λ) :
    Used O D E A t l ∧ V O f s y + jarRepeats O D E t l ≤ V A true (jarGapStart O t l) y := by
  induction l generalizing f s y with
  | nil =>
    refine ⟨fun pre p c tail eq => (by cases pre <;> cases eq),?_⟩
    have hv : V O f s y = 0 := by
      apply (value_answer acc.ext.old f s y).unique reads_raise acc.ext.old.1
      refine .leaf ?_
      intro r hr cov
      have b := gap_bound acc.ext.old (w := jarWindow f s) (fun _ h => (bounds h).2.trans hs)
        tr hr cov
      exact (bounds hr).1.not_ge b
    rw [hv,jarRepeats]
    exact Nat.zero_le _
  | cons z l ih =>
    obtain ⟨p,c⟩ := z
    have whole := tr
    rw [jarTrace] at tr
    obtain ⟨hp,hc,eq,tail⟩ := tr
    have ho := acc.ext.old
    have hf := stamp_spec ho.1 hp.1.1 O.2
    have hu := (bounds hp.1.2.1).2.trans hs
    have hit := hp.1.2.2
    have used := all_fire rule paths acc ht (inside _ List.mem_cons_self) hu eq tail
    obtain ⟨used',gain⟩ := ih (f := false) hu tail
      (fun _ hz => inside _ (List.mem_cons_of_mem _ hz))
    constructor
    · intro pre q d rest he
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at he
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
        exact used
      | cons z pre =>
        exact used' pre q d rest (List.cons.inj he).2
    have same := quiet paths ho (y := y) (f := f) (t := s) (e := true) (s := stamp O.1 t p)
      (fun v hv => ⟨fun h => ⟨(bounds h).1,gap_bound ho (w := jarWindow f s)
        (fun _ h' => (bounds h').2.trans hs) whole h hv⟩,fun h => down hp.1.2.1 h⟩)
    have offer := (rule (O.2 p) (shift p.1 (V O false (stamp O.1 t p)))).2.2.2.2.1 _ hit
    change c = jarOffset (O.2 p) (shift p.1 (V O false (stamp O.1 t p))) at eq
    rw [← eq] at offer
    have step : (V O f s y : ℤ) =
        (V O false (stamp O.1 t p) (p.1+c) : ℤ) + weight (O.2 p) (y-p.1) c := by
      rw [same.1, launch ho hf hit,offer,shift,add_comm c p.1]
    have b := labels reward acc.ext.new acc.rejected (acc.ext.copy _ _ _ hf)
      hit hc (gap_lt hf.1.1 tail) used
    rw [jarRepeats,jarGapStart]
    omega

lemma gain (reward : JarReward) (rule : JarParentRule) (paths : JarParentPaths)
    (acc : Accepts Λ T O D E A) (ht : t ≤ T) (hz : Z O true t y = 0)
    (inside : ∀ z ∈ (jarSelected O.1 O.2 true t y).1, z.1.1 ∈ Λ) :
    JarRepeatGain O D E A t y := by
  have tr := selected_trace paths acc.ext.old true t y
  unfold Z at hz
  rw [hz] at tr
  obtain ⟨used,b⟩ := trace_gain reward rule paths acc ht le_rfl tr inside
  have le : jarGapStart O t (jarSelected O.1 O.2 true t y).1 ≤ t := by
    generalize (jarSelected O.1 O.2 true t y).1 = l at tr ⊢
    cases l with
    | nil => exact bot_le
    | cons z l => rw [jarTrace] at tr; exact tr.1.1.2.1.2
  exact ⟨used,b.trans (mono acc.ext.new (Ioc_subset_Ioc_right le))⟩

end TetrominoDeposition.EveryJar.Repeat
