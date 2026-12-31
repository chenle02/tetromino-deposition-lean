/-
Le Chen. The gain from supported launches. An accepted supported launch at the present site of
the chosen path raises the line there by at least one unit, whatever the type of the next
visit. The legs cover the whole interval, so this gain serves all fractions up to one half.
Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.LegTickets
public import TetrominoDeposition.Cell.SiteMarks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

/-- The path is at site z.1 from its visit z up to the previous one. Below the last visit it
is at the site 0. Only supported launches of priority false are tested. -/
def stayLegs (O : ParentHistory) (r T : Time) : Time → List Slot → List Leg
  | t, [] => [⟨0,false,false,r,t⟩]
  | t, z::l => ⟨z.1,false,false,stamp O.1.1 T z,t⟩ :: stayLegs O r T (stamp O.1.1 T z) l

/-- The site of the path above its latest visit. -/
def legHead : List Slot → ℤ
  | [] => 0
  | z::_ => z.1

variable {O D A : ParentHistory} {X : Bits} {Λ : Finset ℤ} {u : ℝ} {r s t v T : Time}
  {w : Set Time} {i c : ℤ} {l : List Slot}

lemma stayLegs_top (O : ParentHistory) (r T t : Time) (l : List Slot) :
    legTop r (stayLegs O r T t l) = t := by cases l <;> rfl

lemma stayLegs_order (h : gapOrder O r T l) (ht : lastVisit O r T l ≤ t) :
    legOrder r (stayLegs O r T t l) := by
  induction l generalizing t with
  | nil => exact ⟨trivial,le_rfl,ht⟩
  | cons z l ih => exact ⟨ih h.1 h.2.le,(stayLegs_top _ _ _ _ _).le,ht⟩

lemma stayLegs_length (h : gapOrder O r T l) (ht : lastVisit O r T l ≤ t) :
    legLength (stayLegs O r T t l) = t - r := by
  induction l generalizing t with
  | nil => simp [stayLegs,legLength]
  | cons z l ih =>
    rw [stayLegs,legLength,ih h.1 h.2.le]
    exact tsub_add_tsub_cancel ht (h.1.lower.trans h.2.le)

lemma stayLegs_rate {α β : unitInterval} (O : ParentHistory) (r T t : Time) (l : List Slot) :
    legRate α β (bitMass α false * bitMass β false) (stayLegs O r T t l) := by
  induction l generalizing t with
  | nil =>
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact le_rfl
  | cons z l ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact le_rfl
    exact ih _ g hg

/-- Every launch at a site raises its line by at least one unit. -/
lemma launch_gain (ha : good A.1.1) (u : ℝ) (f : ℕ → Time) (F : Finset ℕ)
    (hf : StrictMonoOn f (F : Set ℕ)) (hst : s ≤ t)
    (hk : ∀ k ∈ F, f k ∈ Ioc s t ∧ ring A.1.1 i (f k)) :
    lineValue u A s i + (F.card : ℝ) ≤ lineValue u A t i := by
  induction F using Finset.induction_on_max generalizing t with
  | empty => simpa using line_mono ha u i hst
  | insert k F hlt ih =>
    have hkm : k ∈ insert k F := Finset.mem_insert_self _ _
    have hsub : (F : Set ℕ) ⊆ ↑(insert k F : Finset ℕ) := fun _ h => Finset.mem_insert_of_mem h
    obtain ⟨hkv,hkr⟩ := hk k hkm
    -- stop between the earlier launches and the last one
    have hq : lineValue u A s i + (F.card : ℝ) ≤ priorValue u A (f k) i := by
      rcases F.eq_empty_or_nonempty with rfl|hn
      · simpa using line_prior ha u i hkv.1
      · have hm := F.max'_mem hn
        have hl := hf (hsub hm) hkm (hlt _ hm)
        refine (ih (hf.mono hsub) (hk _ (hsub hm)).1.1.le fun j hj => ⟨⟨(hk j (hsub hj)).1.1,
          ?_⟩,(hk j (hsub hj)).2⟩).trans (line_prior ha u i hl)
        exact (hf.mono hsub).monotoneOn hj hm (F.le_max' j hj)
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hlt k h)),Nat.cast_add,
      Nat.cast_one,← add_assoc]
    exact (add_le_add_left hq 1).trans ((line_stay ha hkr u).trans (line_mono ha u i hkv.2))

lemma supported_eligible (ho : good O.1.1) (hst : s < t) (e : Bool)
    (hq : ∀ v ∈ Ioo s t, ¬ring O.1.1 i v) (hm : ancestor u r s O i = 0) :
    eligible u r t O i false e = true := by
  have hc : proposedOffset u t O i false e = 0 := by
    have h : proposedOffset u t O i false e ∈ readers (cell false) := best_legal _ _ _ _
    rw [(cell_data _).2.1] at h
    simpa using h
  unfold eligible
  rw [hc,add_zero,mark_before ho u r hst hq,hm]
  simp

/-- One leg: the path stays at i without an ordinary launch. -/
lemma stay_leg (h : AcceptsRepeats u r T Λ O A D X) (hi : i ∈ Λ) (hrs : r ≤ s) (hst : s ≤ t)
    (htT : t ≤ T) (hq : ∀ v ∈ Ioc s t, ¬ring O.1.1 i v) (hm : ancestor u r s O i = 0) :
    lineValue u A s i + (legHits ⟨i,false,false,s,t⟩ D X : ℝ) ≤ lineValue u A t i := by
  refine launch_gain h.faster u (arrival D.1.1 i t) _ ?_ hst ?_
  · intro j _ k hk hjk
    have hk' := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1).2
    exact arrival_order h.discarded.1 hjk hk'
  intro k hk
  obtain ⟨hk',he,hd,hx⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk'
  obtain ⟨ha,hk''⟩ := arrival_spec h.discarded.1 hu
  have hsa := before_arrival h.discarded.1 hu hl
  have hat := arrival_horizon D.1.1 i t k
  have hs' : slotAt D.1.1 i (arrival D.1.1 i t k) = (i,k) := Prod.ext rfl hk''
  have hb := h.accepts i hi _ ⟨hrs.trans_lt hsa,hat.trans htT⟩ ha
  dsimp only at he hd hx hb
  rw [hs',he,hd] at hb
  exact ⟨⟨hsa,hat⟩,(hb hx (supported_eligible h.ordinary hsa false
    (fun v hv => hq v ⟨hv.1,hv.2.le.trans hat⟩) hm)).1⟩

lemma legHits_stop {g g' : Leg} (hs : g.site = g'.site) (he : g.kind = g'.kind)
    (hr : g.rank = g'.rank) (ha : g.start = g'.start)
    (hn : D.1.1 g.site g.stop = D.1.1 g'.site g'.stop) : legHits g D X = legHits g' D X := by
  obtain ⟨_,_,_,_,_⟩ := g
  obtain ⟨_,_,_,_,_⟩ := g'
  subst hs he hr ha
  simp only at hn
  unfold legHits
  rw [hn]

/-- Stop a little before v, when nothing is proposed at v itself at the site of the path. -/
lemma stay_before (O : ParentHistory) (r T : Time) (l : List Slot)
    (hn : D.1.1 (legHead l) s = D.1.1 (legHead l) v) :
    legTotal D X (stayLegs O r T s l) = legTotal D X (stayLegs O r T v l) := by
  cases l with
  | nil => exact congrArg (· + 0) (legHits_stop rfl rfl rfl rfl hn)
  | cons z l =>
    exact congrArg (· + legTotal D X (stayLegs O r T (stamp O.1.1 T z) l))
      (legHits_stop (g:=⟨z.1,false,false,_,s⟩) (g':=⟨z.1,false,false,_,v⟩) rfl rfl rfl rfl hn)

lemma visits_head (ho : good O.1.1) (hrt : r ≤ t) (h : visits u O (Ioc r t) i l)
    (hm : ancestor u r t O i = 0) : legHead l = i := by
  cases l with
  | nil =>
    rw [quiet_mark ho u r hrt h,mark_cut ho] at hm
    exact hm.symm
  | cons z l =>
    obtain ⟨_,_,_,_,rfl,_⟩ := h
    rfl

/-- The gain from the supported proposals at the present sites of the path. -/
theorem stay_gain (h : AcceptsRepeats u r T Λ O A D X) (h₀ : 0 ∈ Λ)
    (hd : ∀ i j t, ring O.1.1 i t → ¬ring D.1.1 j t) (ht : t ∈ Icc r T)
    (hm : ancestor u r t O i = 0) (hl : visits u O (Ioc r t) i l) (hb : ∀ z ∈ l, z.1 ∈ Λ) :
    lineValue u O t i + (legTotal D X (stayLegs O r T t l) : ℝ) ≤ lineValue u A t i := by
  induction l generalizing t i with
  | nil =>
    have hi : 0 = i := visits_head h.ordinary ht.1 hl hm
    subst hi
    have hq : ∀ v ∈ Ioc r t, ¬ring O.1.1 0 v := hl
    have hg := stay_leg h h₀ le_rfl ht.1 ht.2 hq
      ((quiet_mark h.ordinary u r ht.1 hq).symm.trans hm)
    rw [← line_quiet h.ordinary u ht.1 hq,h.start 0]
    exact hg
  | cons z l ih =>
    obtain ⟨v,hv,hr,ht',rfl,hl⟩ := hl
    rw [gap_window hv.2] at hl
    let z := slotAt O.1.1 i v
    let c := proposedOffset u v O i (O.1.2 z) (O.2 z)
    obtain ⟨ha,hq,_⟩ := visit_gap h.ordinary hv.1 hv.2 hl
    have hvT := hv.2.trans ht.2
    have hquiet : ∀ b ∈ Ioc v t, ¬ring O.1.1 i b := fun b hb' hr' =>
      hb'.1.not_ge (ht' b ⟨hv.1.trans hb'.1,hb'.2⟩ hr')
    -- a time s just before v
    obtain ⟨q,hqv,hq'⟩ := left_near (h.discarded.1 (i+c)).2.1 hr.1
    let s := max q (lastVisit O r t l)
    have hsv : s < v := max_lt hqv ha.2
    have hrs : r ≤ s := ha.1.trans (le_max_right _ _)
    have hns : D.1.1 (i+c) s = D.1.1 (i+c) v := by
      rw [hq' s (le_max_left _ _) hsv]
      exact ((h.discarded.1 (i+c)).2.1.leftLim_le le_rfl).antisymm
        (le_of_not_gt fun hlt => hd i (i+c) v hr ⟨hr.1,hlt⟩)
    have hqs : ∀ b ∈ Ioo s v, ¬ring O.1.1 (i+c) b := fun b hb' =>
      hq b ⟨(le_max_right _ _).trans_lt hb'.1,hb'.2⟩
    have hls : visits u O (Ioc r s) (i+c) l := by
      refine restrict_visits hl (fun _ hb' => ⟨hb'.1,hb'.2.trans_lt hsv⟩)
        (fun _ hb' => hb'.1) fun b hb' hr' => ?_
      exact le_of_not_gt fun hlt => hqs b ⟨hlt,hb'.2⟩ hr'
    obtain ⟨he,hmark⟩ := last_value h.ordinary hv hr ht' (c:=c) rfl hsv hqs
    have hms : ancestor u r s O (i+c) = 0 := hmark.symm.trans hm
    have h₁ := ih ⟨hrs,hsv.le.trans hvT⟩ hms hls
      (fun j hj => hb j (List.mem_cons_of_mem _ hj))
    have hhead := visits_head h.ordinary hrs hls hms
    rw [stay_before (v:=v) O r T l (by rw [hhead]; exact hns)] at h₁
    obtain ⟨har,hae,_⟩ := h.keep i v ⟨hv.1,hvT⟩ hr
    have h₂ : priorValue u A v (i+c) + (if c = 0 then 1 else 0) ≤ lineValue u A v i :=
      line_offer h.faster har hae.symm u (best_legal _ _ _ _)
    have h₃ := line_prior h.faster u (i+c) hsv
    have h₄ := stay_leg (i:=i) h (hb (slotAt O.1.1 i v) (by simp)) hv.1.le hv.2 ht.2 hquiet
      ((quiet_mark h.ordinary u r hv.2 hquiet).symm.trans hm)
    have hz : stamp O.1.1 T (slotAt O.1.1 i v) = v := (arrival_of_ring h.ordinary.1 hr hvT).2
    rw [stayLegs,hz,legTotal,Nat.cast_add,he]
    change _ + ((legHits ⟨i,false,false,v,t⟩ D X : ℝ) + _) ≤ _
    linarith

end TetrominoDeposition.Mix
