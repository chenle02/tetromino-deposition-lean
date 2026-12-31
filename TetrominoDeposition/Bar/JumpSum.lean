/- Le Chen. The two orders of launch and shift, summed over the sites, give the integrand of the
price summed over the cuts: `JumpSum` of Bar/RingTarget.lean. `jumpSum_of` proves it from four
statements of Bar/LaunchTarget.lean and from `PassageExchange` (Bar/WinnerTarget.lean), which are
proved in their own files. Book, Chapter 20. -/
module

public import TetrominoDeposition.Bar.RingStep
public import TetrominoDeposition.Bar.LaunchTarget
public import TetrominoDeposition.Bar.WinnerTarget

@[expose] public section
noncomputable section

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup tiePrices)

/-! ### The sum for a finite array whose list entries lie to the left -/

section Arrays

variable {σ ρ : ℝ} {F H : ℤ → WithBot ℝ} {lab : ℤ → Option Bool}

lemma label_vacant {a : ℤ} (h : F a = ⊥) : launchLab ρ a F lab = lab := by
  funext x
  unfold launchLab
  rw [h, WithBot.bot_add]
  simp only [not_lt_bot, ite_false, ite_self]

/-- Totals for the launch at `a`: shift first, and launch first. -/
def lastVal (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (a : ℤ) : ℝ :=
  WithBot.unbotD 0 (lastBot a F H lab)

def firstVal (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (a : ℤ) : ℝ :=
  WithBot.unbotD 0 (firstBot a F H lab)

/-- What the launch at `z` or at `z + 1` gains at the boundary `z`, `z + 1`. -/
def pairGain (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (z : ℤ) : ℝ :=
  let u := WithBot.unbotD 0 (F z)
  let w := WithBot.unbotD 0 (F (z + 1))
  max (min (u + move) w + WithBot.unbotD 0 (H (if u + move > w then z+1 else z)) -
      firstVal F H lab z) 0 +
    max (min u (w + move) + WithBot.unbotD 0 (H (if w + move > u then z-1 else z)) -
      firstVal F H lab (z+1)) 0

lemma unbot_max {g h : WithBot ℝ} {q : ℝ} (hg : g ≠ ⊥) (hh : h ≠ ⊥) :
    WithBot.unbotD 0 (max g ((q : WithBot ℝ) + h)) - WithBot.unbotD 0 g =
      max (q + WithBot.unbotD 0 h - WithBot.unbotD 0 g) 0 := by
  obtain ⟨g, rfl⟩ := WithBot.ne_bot_iff_exists.1 hg
  obtain ⟨h, rfl⟩ := WithBot.ne_bot_iff_exists.1 hh
  rw [← WithBot.coe_add, ← WithBot.coe_max]
  simp only [WithBot.unbotD_coe]
  rw [← max_sub_sub_right, sub_self, max_comm]

variable (hV : ∀ x, lab x = none ↔ F x = ⊥) (hF : {x | F x ≠ ⊥}.Finite)
  (hH : ∀ x, H x ≠ ⊥) (hO : ∀ x y, lab x = some true → lab y = some false → x < y)

include hH in
lemma total_ne_bot {G : ℤ → WithBot ℝ} (hG : {x | G x ≠ ⊥}.Finite) {x : ℤ} (hx : G x ≠ ⊥) :
    gSup G H ≠ ⊥ := fun h => by
  have h1 : G x + H x ≤ gSup G H := le_csSup (bdd_total hG) ⟨x, rfl⟩
  rw [h, le_bot_iff, WithBot.add_eq_bot] at h1
  exact h1.elim hx (hH x)

include hV hF hH in
/-- A launch at a reached site leaves a total. -/
lemma first_ne_bot {a : ℤ} (ha : F a ≠ ⊥) : firstBot a F H lab ≠ ⊥ := by
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.1 ha
  have hG : {x | shiftArr (launchArr stay move a F) (launchLab move a F lab) x ≠ ⊥}.Finite :=
    finite_shift (finite_launch _ _ _ hF)
  rcases h : lab a with _ | _ | _
  · exact (ha ((hV a).1 h)).elim
  · exact total_ne_bot hH hG (ne_bot_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe _)
      (self_stay (σ := stay) (ρ := move) hv.symm h)))
  · exact total_ne_bot hH hG (ne_bot_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe _)
      (self_left (σ := stay) (ρ := move) hv.symm h)))

/-- Where the site `x` lands after the shift. -/
def landing (lab : ℤ → Option Bool) (x : ℤ) : ℤ := if lab x = some true then x - 1 else x

include hV in
lemma shift_landing {b : ℤ} (hb : shiftArr F lab b ≠ ⊥) : ∃ x, F x ≠ ⊥ ∧ landing lab x = b := by
  unfold shiftArr at hb
  by_cases h : lab (b+1) = some true
  · exact ⟨b+1, fun h' => by rw [(hV _).2 h'] at h; simp at h, by
      rw [landing, ite_eq_left h, add_sub_cancel_right]⟩
  · rw [ite_eq_right h, max_bot_right] at hb
    by_cases h' : lab b = some true
    · rw [ite_eq_left h'] at hb; exact (hb rfl).elim
    · rw [ite_eq_right h'] at hb
      exact ⟨b, hb, by rw [landing, ite_eq_right h']⟩

include hV hO in
lemma landing_inj {x y : ℤ} (hx : F x ≠ ⊥) (hy : F y ≠ ⊥) (h : landing lab x = landing lab y) :
    x = y := by
  have hs {x : ℤ} (hx : F x ≠ ⊥) : lab x = some true ∨ lab x = some false := by
    rcases h : lab x with _ | _ | _
    · exact (hx ((hV x).1 h)).elim
    · exact .inr rfl
    · exact .inl rfl
  unfold landing at h
  rcases hs hx with h1 | h1 <;> rcases hs hy with h2 | h2
  · rw [ite_eq_left h1, ite_eq_left h2] at h; omega
  · have := hO x y h1 h2
    rw [ite_eq_left h1, ite_eq_right (by rw [h2]; simp)] at h; omega
  · have := hO y x h2 h1
    rw [ite_eq_right (by rw [h1]; simp), ite_eq_left h2] at h; omega
  · rwa [ite_eq_right (by rw [h1]; simp), ite_eq_right (by rw [h2]; simp)] at h

variable (hL : ShiftLaunchLeft) (hR : ShiftLaunchRight) (hTL : TotalLeft) (hTR : TotalRight)

include hV hF hH hO hL hR hTL hTR in
/-- One reached site: the two orders differ only at the boundary. -/
lemma site_gain {x : ℤ} (hx : F x ≠ ⊥) :
    lastVal F H lab (landing lab x) - firstVal F H lab x =
      if lab x = some true then
        (if lab (x+1) = some false then
          max (min (WithBot.unbotD 0 (F x) + move) (WithBot.unbotD 0 (F (x+1))) +
            WithBot.unbotD 0 (H (if WithBot.unbotD 0 (F x) + move > WithBot.unbotD 0 (F (x+1))
              then x+1 else x)) - firstVal F H lab x) 0 else 0)
      else
        (if lab (x-1) = some true then
          max (min (WithBot.unbotD 0 (F (x-1))) (WithBot.unbotD 0 (F x) + move) +
            WithBot.unbotD 0 (H (if WithBot.unbotD 0 (F x) + move > WithBot.unbotD 0 (F (x-1))
              then x-1-1 else x-1)) - firstVal F H lab x) 0 else 0) := by
  have hV' : Vacant F lab := fun y hy => (hV y).1 hy
  have hval {y : ℤ} (h : lab y ≠ none) : F y = ((WithBot.unbotD 0 (F y) : ℝ) : WithBot ℝ) := by
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.1 fun h' => h ((hV y).2 h')
    rw [← hv]; rfl
  have hbd (a : ℤ) : BddAbove (range fun x =>
      shiftArr (launchArr stay move a F) (launchLab move a F lab) x + H x) :=
    bdd_total (finite_shift (finite_launch _ _ _ hF))
  have hne := first_ne_bot (H := H) hV hF hH hx
  have hlf (y : ℤ) (h1 : lab x = some true) (h2 : y ≤ x) : lab y ≠ some false := fun h =>
    absurd (hO x y h1 h) (not_lt.2 h2)
  have hrt (y : ℤ) (h1 : lab x = some false) (h2 : x ≤ y) : lab y ≠ some true := fun h =>
    absurd (hO y x h h1) (not_lt.2 h2)
  by_cases h1 : lab x = some true
  · rw [ite_eq_left h1, landing, ite_eq_left h1]
    by_cases h2 : lab (x+1) = some false
    · rw [ite_eq_left h2]
      have e := hTL stay move F H lab x _ _ hV' h1 h2 (hlf _ h1 (by omega))
        (hval (by rw [h1]; simp)) (hval (by rw [h2]; simp)) (hbd x)
      unfold lastVal firstVal lastBot
      rw [e]
      exact unbot_max hne (hH _)
    · rw [ite_eq_right h2]
      have e := hL stay move F lab x hV' h1 (hlf _ h1 (by omega)) h2
      unfold lastVal firstVal lastBot firstBot
      rw [e, sub_self]
  · have h1' : lab x = some false := by
      rcases h : lab x with _ | _ | _
      · exact (hx ((hV x).1 h)).elim
      · rfl
      · exact (h1 h).elim
    rw [ite_eq_right h1, landing, ite_eq_right h1]
    by_cases h2 : lab (x-1) = some true
    · rw [ite_eq_left h2]
      have hx1 : x - 1 + 1 = x := by ring
      have e := hTR stay move F H lab (x-1) _ _ h2 (by rw [hx1]; exact h1')
        (hrt _ h1' (by omega)) (hval (by rw [h2]; simp))
        (by rw [hx1]; exact hval (by rw [h1']; simp))
        (hbd _)
      rw [hx1] at e
      unfold lastVal firstVal lastBot
      rw [e]
      exact unbot_max hne (hH _)
    · rw [ite_eq_right h2]
      have e := hR stay move F lab x h1' h2 (hrt _ h1' (by omega))
      unfold lastVal firstVal lastBot firstBot
      rw [e, sub_self]

include hV hF hH hO hL hR hTL hTR in
/-- The sum over a finite set that contains the reached sites and those next to them. -/
lemma sum_gain (S : Finset ℤ) (hS : ∀ x, F x ≠ ⊥ → x ∈ S ∧ x - 1 ∈ S) :
    (∀ a ∉ S, lastBot a F H lab = gSup (shiftArr F lab) H ∧
      firstBot a F H lab = gSup (shiftArr F lab) H) ∧
    ∑ a ∈ S, (lastVal F H lab a - firstVal F H lab a) =
      ∑ z ∈ S, if lab z = some true ∧ lab (z+1) = some false then pairGain F H lab z else 0 := by
  have first0 (a : ℤ) (ha : F a = ⊥) : firstBot a F H lab = gSup (shiftArr F lab) H := by
    unfold firstBot; rw [launchArr_vacant ha, label_vacant ha]
  have last0 (a : ℤ) (ha : shiftArr F lab a = ⊥) : lastBot a F H lab = gSup (shiftArr F lab) H := by
    unfold lastBot; rw [launchArr_vacant ha]
  have land (x : ℤ) (hx : F x ≠ ⊥) : landing lab x ∈ S := by
    unfold landing; split_ifs
    · exact (hS x hx).2
    · exact (hS x hx).1
  refine ⟨fun a ha => ⟨last0 a ?_, first0 a ?_⟩, ?_⟩
  · by_contra h
    obtain ⟨x, hx, rfl⟩ := shift_landing hV h
    exact ha (land x hx)
  · by_contra h
    exact ha (hS a h).1
  set b := WithBot.unbotD 0 (gSup (shiftArr F lab) H) with hb
  let T := S.filter fun x => F x ≠ ⊥
  have hT {x : ℤ} : x ∈ T ↔ F x ≠ ⊥ := by
    simp only [T, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hS x h).1, h⟩⟩
  have e1 : ∑ a ∈ S, (lastVal F H lab a - b) = ∑ x ∈ T, (lastVal F H lab (landing lab x) - b) := by
    rw [← Finset.sum_image (s := T) (g := landing lab) (f := fun a => lastVal F H lab a - b)
      fun x hx y hy h => landing_inj hV hO (hT.1 hx) (hT.1 hy) h]
    refine (Finset.sum_subset (fun a ha => ?_) fun a _ ha => ?_).symm
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact land x (hT.1 hx)
    · refine sub_eq_zero.2 (congrArg _ (last0 a ?_))
      by_contra h
      obtain ⟨x, hx, rfl⟩ := shift_landing hV h
      exact ha (Finset.mem_image.2 ⟨x, hT.2 hx, rfl⟩)
  have e2 : ∑ a ∈ S, (firstVal F H lab a - b) = ∑ x ∈ T, (firstVal F H lab x - b) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_).symm
    exact sub_eq_zero.2 (congrArg _ (first0 a (not_not.1 fun h => ha (hT.2 h))))
  have e3 : ∑ a ∈ S, (lastVal F H lab a - firstVal F H lab a) =
      ∑ x ∈ T, (lastVal F H lab (landing lab x) - firstVal F H lab x) := by
    have h1 := congrArg₂ (· - ·) e1 e2
    simp only [← Finset.sum_sub_distrib, sub_sub_sub_cancel_right] at h1
    exact h1
  rw [e3, Finset.sum_congr rfl fun x hx =>
    site_gain hV hF hH hO hL hR hTL hTR (hT.1 hx)]
  -- the terms of the list sit at `z`, those of the singleton at `z + 1`
  have hne {x : ℤ} {c : Bool} (h : lab x = some c) : F x ≠ ⊥ := fun h' => by
    rw [(hV x).2 h'] at h; simp at h
  let p := fun z => lab z = some true ∧ lab (z+1) = some false
  let g1 := fun z => max (min (WithBot.unbotD 0 (F z) + move) (WithBot.unbotD 0 (F (z+1))) +
    WithBot.unbotD 0 (H (if WithBot.unbotD 0 (F z) + move > WithBot.unbotD 0 (F (z+1))
      then z+1 else z)) - firstVal F H lab z) 0
  let g2 := fun z => max (min (WithBot.unbotD 0 (F z)) (WithBot.unbotD 0 (F (z+1)) + move) +
    WithBot.unbotD 0 (H (if WithBot.unbotD 0 (F (z+1)) + move > WithBot.unbotD 0 (F z)
      then z-1 else z)) - firstVal F H lab (z+1)) 0
  have s1 : ∑ x ∈ T, (if p x then g1 x else 0) = ∑ z ∈ S, if p z then g1 z else 0 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ite_eq_right fun h => ?_
    exact ha (hT.2 (hne h.1))
  have s2 : ∑ x ∈ T, (if p (x-1) then g2 (x-1) else 0) = ∑ z ∈ S, if p z then g2 z else 0 := by
    rw [← Finset.sum_image (s := T) (g := fun x : ℤ => x - 1)
      (f := fun z => if p z then g2 z else 0) fun x _ y _ h => sub_left_injective h]
    refine Finset.sum_subset (fun a ha => ?_) fun a _ ha => ite_eq_right fun h => ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact (hS x (hT.1 hx)).2
    · exact ha (Finset.mem_image.2 ⟨a+1, hT.2 (hne h.2), add_sub_cancel_right a 1⟩)
  have e4 : ∑ z ∈ S, (if p z then pairGain F H lab z else 0) =
      ∑ z ∈ S, (if p z then g1 z else 0) + ∑ z ∈ S, if p z then g2 z else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · rfl
    · exact (add_zero _).symm
  change _ = ∑ z ∈ S, if p z then pairGain F H lab z else 0
  rw [e4, ← s1, ← s2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : x - 1 + 1 = x := by ring
  simp only [p, g1, g2, hx1]
  rcases h : lab x with _ | _ | _
  · exact (hT.1 hx ((hV x).1 h)).elim
  · simp
  · simp

end Arrays

/-! ### The scores at a cut -/

section Cut

variable {n : Counts} {r hor : Time} {l : Ordered.Offers} {bp : ℝ}

/-- Two scores of the crossed starts do no better than those of the ordered ones. -/
lemma scores_exchange (hE : PassageExchange) (hn : good n) (hr : r ≤ hor)
    (hl : ∀ k : Fin l.size, l.site k < l.j) {x y : ℤ} (hxy : x ≤ y) :
    dA n edgeMarks r hor l y + dJ n edgeMarks r hor l x ≤
      dA n edgeMarks r hor l x + dJ n edgeMarks r hor l y := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨(⟨0, l.nonempty⟩ : Fin l.size),
    Finset.mem_univ _⟩ fun k : Fin l.size =>
      ((l.offer k : ℝ) : WithBot ℝ) + pval n edgeMarks r hor y (l.site k)
  have hA : dA n edgeMarks r hor l y =
    ((l.offer k : ℝ) : WithBot ℝ) + pval n edgeMarks r hor y (l.site k) := hk
  have hk' : ((l.offer k : ℝ) : WithBot ℝ) + pval n edgeMarks r hor x (l.site k) ≤
      dA n edgeMarks r hor l x :=
    Finset.le_sup (f := fun k : Fin l.size =>
      ((l.offer k : ℝ) : WithBot ℝ) + pval n edgeMarks r hor x (l.site k)) (Finset.mem_univ k)
  refine le_trans ?_ (add_le_add_left hk' _)
  rw [hA, add_assoc, add_assoc]
  refine add_le_add_right ?_ _
  change pval n edgeMarks r hor y (l.site k) + pval n edgeMarks r hor x l.j ≤
    pval n edgeMarks r hor x (l.site k) + pval n edgeMarks r hor y l.j
  rcases pval_bot_or_int (n := n) (m := edgeMarks) (s := r) (t := hor) (x := y) (y := l.site k)
    with h | ⟨p, h⟩
  · rw [h, WithBot.bot_add]; exact bot_le
  rcases pval_bot_or_int (n := n) (m := edgeMarks) (s := r) (t := hor) (x := x) (y := l.j)
    with h' | ⟨q, h'⟩
  · rw [h', WithBot.add_bot]; exact bot_le
  obtain ⟨v, w, hv, hw, hle⟩ := hE n hn r hor hr (l.site k) l.j y x p q (hl k) hxy
    (pval_coe.1 h) (pval_coe.1 h')
  rw [h, h', pval_coe.2 hv, pval_coe.2 hw, ← WithBot.coe_add, ← WithBot.coe_add]
  exact WithBot.coe_le_coe.2 (by exact_mod_cast hle)

lemma lab_none (x : ℤ) : labAt n edgeMarks r hor l bp x = none ↔
    fArr n edgeMarks r hor l bp x = ⊥ := by
  unfold labAt
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · simp [h1]
  · simp [h1]

lemma lab_false {x : ℤ} : labAt n edgeMarks r hor l bp x = some false ↔
    dA n edgeMarks r hor l x < dJ n edgeMarks r hor l x + (bp : WithBot ℝ) := by
  unfold labAt
  split_ifs with h1 h2
  · simp only [false_iff]
    intro h
    have h3 : dJ n edgeMarks r hor l x + (bp : WithBot ℝ) ≤ fArr n edgeMarks r hor l bp x :=
      le_max_right _ _
    rw [h1, le_bot_iff] at h3
    rw [h3] at h
    exact not_lt_bot h
  · simp [h2]
  · simp [h2]

lemma lab_true {x : ℤ} (h : labAt n edgeMarks r hor l bp x = some true) :
    dA n edgeMarks r hor l x ≠ ⊥ ∧
      dJ n edgeMarks r hor l x + (bp : WithBot ℝ) ≤ dA n edgeMarks r hor l x := by
  have h1 : ¬ dA n edgeMarks r hor l x < dJ n edgeMarks r hor l x + (bp : WithBot ℝ) := fun h' => by
    rw [lab_false.2 h'] at h; simp at h
  have h2 := not_lt.1 h1
  refine ⟨fun h3 => ?_, h2⟩
  have h4 : fArr n edgeMarks r hor l bp x = ⊥ := by
    unfold fArr; rw [h3, max_eq_right bot_le]; exact le_bot_iff.1 (h2.trans h3.le)
  rw [(lab_none x).2 h4] at h
  simp at h

/-- The sites of the list lie to the left of those of the singleton. -/
lemma lab_ordered (hE : PassageExchange) (hn : good n) (hr : r ≤ hor)
    (hl : ∀ k : Fin l.size, l.site k < l.j) (x y : ℤ)
    (hx : labAt n edgeMarks r hor l bp x = some true)
    (hy : labAt n edgeMarks r hor l bp y = some false) : x < y := by
  by_contra h
  have h1 := scores_exchange hE hn hr hl (not_lt.1 h)
  obtain ⟨h2, h3⟩ := lab_true hx
  have h4 := lab_false.1 hy
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 h2
  have h5 : dJ n edgeMarks r hor l y ≠ ⊥ := fun h' => by
    rw [h', WithBot.bot_add] at h4; exact not_lt_bot h4
  obtain ⟨j, hj⟩ := WithBot.ne_bot_iff_exists.1 h5
  have h6 : dA n edgeMarks r hor l x + dJ n edgeMarks r hor l y ≠ ⊥ := by
    rw [← ha, ← hj, ← WithBot.coe_add]; exact WithBot.coe_ne_bot
  have h8 : dA n edgeMarks r hor l y + dJ n edgeMarks r hor l x ≠ ⊥ := fun h' => h6
    (le_bot_iff.1 (h1.trans h'.le))
  obtain ⟨a', ha'⟩ := WithBot.ne_bot_iff_exists.1
    fun h' : dA n edgeMarks r hor l y = ⊥ => h8 (by rw [h', WithBot.bot_add])
  obtain ⟨j', hj'⟩ := WithBot.ne_bot_iff_exists.1
    fun h' : dJ n edgeMarks r hor l x = ⊥ => h8 (by rw [h', WithBot.add_bot])
  rw [← ha, ← hj'] at h3
  rw [← ha', ← hj] at h4
  rw [← ha, ← hj, ← ha', ← hj'] at h1
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at h3
  rw [← WithBot.coe_add, WithBot.coe_lt_coe] at h4
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h1
  linarith

/-- Off the tie prices the prices of the cut are those with the list at `z` and the singleton at
`z + 1`. -/
lemma priceSet_iff (hbp : bp ∉ tiePrices l) (t : ℝ) (z : ℤ) :
    bp ∈ priceSet move n edgeMarks r hor l (t, z) ↔
      labAt n edgeMarks r hor l bp z = some true ∧
        labAt n edgeMarks r hor l bp (z+1) = some false := by
  have h0 (x : ℤ) : dA n edgeMarks r hor l x + (((0:ℤ):ℝ) : WithBot ℝ) =
      dA n edgeMarks r hor l x := by simp
  constructor
  · rintro ⟨h1, h2, -, -⟩
    have h1 : dJ n edgeMarks r hor l z + (bp : WithBot ℝ) < dA n edgeMarks r hor l z := h1
    refine ⟨?_, lab_false.2 h2⟩
    unfold labAt
    rw [ite_eq_right, ite_eq_right (not_lt.2 h1.le)]
    exact fun h => ne_bot_of_gt h1 (le_bot_iff.1 ((le_max_left _ _).trans h.le))
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := lab_true h1
    have h5 := lab_false.1 h2
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 h3
    have h6 := ne_bot_of_gt h5
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.1 h6
    have eu : uVal n edgeMarks r hor l (t, z) bp = a := by
      unfold uVal fArr; dsimp only; rw [max_eq_left h4, ← ha]; rfl
    have ew : wVal n edgeMarks r hor l (t, z) bp = b := by
      unfold wVal fArr; dsimp only; rw [max_eq_right h5.le, ← hb]; rfl
    refine ⟨h4.lt_of_ne fun h => h3 ?_, h5, ?_, ?_⟩
    · have h' := no_tie hbp 0 z z ((h0 z).trans h.symm)
      exact h.symm.trans h'
    · rw [eu, ew]
      intro h
      refine h6 (no_tie hbp 3 z (z+1) ?_)
      rw [← ha, ← hb, ← WithBot.coe_add, ← h]
      norm_num [move]
    · rw [eu, ew]
      intro h
      refine h6 (no_tie hbp (-3) z (z+1) ?_)
      rw [← ha, ← hb, ← WithBot.coe_add, ← h]
      norm_num [move]

theorem jumpSum_of (hL : ShiftLaunchLeft) (hR : ShiftLaunchRight) (hTL : TotalLeft)
    (hTR : TotalRight) (hE : PassageExchange) : JumpSum := by
  intro n hn r hor hr l hl bp hbp
  have hF : {x | fArr n edgeMarks r hor l bp x ≠ ⊥}.Finite := finite_fArr hn
  let S := hF.toFinset ∪ hF.toFinset.image fun x => x - 1
  have hS (x : ℤ) (hx : fArr n edgeMarks r hor l bp x ≠ ⊥) : x ∈ S ∧ x - 1 ∈ S :=
    ⟨Finset.mem_union_left _ (hF.mem_toFinset.2 hx),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hF.mem_toFinset.2 hx))⟩
  obtain ⟨h1, h2⟩ := sum_gain (H := hMax n edgeMarks r) lab_none hF (fun x => hMax_ne_bot hn x)
    (lab_ordered hE hn hr hl) hL hR hTL hTR S hS
  refine ⟨S, h1, fun t z hz hp => hz (hS z fun h => ?_).1, fun t => h2.trans ?_⟩
  · have h3 := ((priceSet_iff hbp t z).1 hp).1
    rw [(lab_none z).2 h] at h3
    simp at h3
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp only [priceSet_iff hbp t z]
    rfl

end Cut

end TetrominoDeposition.Bar
