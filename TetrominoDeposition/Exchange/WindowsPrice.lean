/-
Le Chen. The gain after a launch reads option scores above a threshold only.
Book, Chapter 16. The arrays are in relative sites and normalized: a is the class A, j the
singleton with its price, h the continuation.
-/
module

public import TetrominoDeposition.Exchange.WindowsTarget

@[expose] public section
noncomputable section

open Function Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Windows

open PriceSample

/-! ### Comparisons above a threshold -/

section Order

variable {α : Type*} [LinearOrder α] [OrderBot α] {p q x y p' q' x' y' t : α}

lemma pick_le (hp : max p t = max p' t) (hq : max q t = max q' t) :
    max (if q ≤ p then p else ⊥) t = max (if q' ≤ p' then p' else ⊥) t := by
  have h0 : (⊥:α) ≤ t := bot_le
  grind

lemma pick_lt (hp : max p t = max p' t) (hq : max q t = max q' t) :
    max (if p < q then q else ⊥) t = max (if p' < q' then q' else ⊥) t := by
  have h0 : (⊥:α) ≤ t := bot_le
  grind

omit [OrderBot α] in
lemma pick_two (hp : max p t = max p' t) (hq : max q t = max q' t)
    {u v u' v' : α} (hu : max u t = max u' t) (hv : max v t = max v' t)
    (h1 : u ≤ p) (h1' : u' ≤ p') (h2 : v ≤ q) :
    max (if p < q then v else u) t = max (if p' < q' then v' else u') t := by
  grind

end Order

variable {a j a' j' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {t fl : ℝ} {l : ℤ}

/-- The label of the better entry, class A on ties. -/
def label (a j : ℤ → WithBot ℝ) (i : ℤ) : Option Bool :=
  if max (a i) (j i) = ⊥ then none else if a i < j i then some false else some true

/-- The better entry. -/
def entry (a j : ℤ → WithBot ℝ) (i : ℤ) : WithBot ℝ := max (a i) (j i)

/-- One step at the cut from i to y with reward ρ, under one of the six options. -/
def Step (i y : ℤ) (ρ : ℝ) : Prop :=
  ∃ x, (y = x ∨ y = x-1) ∧ ((i = x ∧ ρ = 0) ∨
    ∃ l : ℤ, (l = 0 ∨ l = 1) ∧ ((i = x ∧ ρ = if x = l then 1 else 0) ∨
      (i = l ∧ (x = l-1 ∨ x = l+1) ∧ ρ = 0)))

/-- Two arrays have the same option scores above t. -/
def Near (t : ℝ) (a a' : ℤ → WithBot ℝ) (h h' : ℤ → ℝ) : Prop :=
  ∀ i y ρ, Step i y ρ →
    max (a i + ((ρ+h y:ℝ):WithBot ℝ)) (t:WithBot ℝ) =
      max (a' i + ((ρ+h' y:ℝ):WithBot ℝ)) (t:WithBot ℝ)

lemma Near.symm (n : Near t a a' h h') : Near t a' a h' h := fun i y ρ hs => (n i y ρ hs).symm

/-- The arrival after the launch at l and the displacement of the entries labelled A. -/
def after (l : ℤ) (a j : ℤ → WithBot ℝ) : ℤ → WithBot ℝ :=
  shiftArr (launchArr l (entry a j)) (launchLab l (entry a j) (label a j))

lemma add_lt_iff {x y : WithBot ℝ} (c : ℝ) : x + (c:WithBot ℝ) < y + (c:WithBot ℝ) ↔ x < y :=
  WithBot.add_lt_add_iff_right WithBot.coe_ne_bot

lemma add_le_iff {x y : WithBot ℝ} (c : ℝ) : x + (c:WithBot ℝ) ≤ y + (c:WithBot ℝ) ↔ x ≤ y :=
  WithBot.add_le_add_iff_right WithBot.coe_ne_bot

/-- The part of the launched array with label A, or with another label. -/
def part (e : Bool) (l : ℤ) (a j : ℤ → WithBot ℝ) (x : ℤ) : WithBot ℝ :=
  if (launchLab l (entry a j) (label a j) x = some true) ↔ e = true
    then launchArr l (entry a j) x else ⊥

lemma after_part (y : ℤ) : after l a j y = max (part false l a j y) (part true l a j (y+1)) := by
  simp only [after,shiftArr,part]
  congr 1
  · by_cases k : launchLab l (entry a j) (label a j) y = some true <;> simp [k]
  · by_cases k : launchLab l (entry a j) (label a j) (y+1) = some true <;> simp [k]

/-- Own entries of one label. -/
def own (e : Bool) (p q : WithBot ℝ) : WithBot ℝ :=
  if e then (if q ≤ p then p else ⊥) else (if p < q then q else ⊥)

lemma own_label (e : Bool) (i : ℤ) :
    (if (label a j i = some true) ↔ e = true then entry a j i else ⊥) = own e (a i) (j i) := by
  unfold label entry own
  rcases lt_or_ge (a i) (j i) with k | k
  · have : j i ≠ ⊥ := ne_bot_of_gt k
    cases e <;> simp [k,k.le,k.not_ge,this]
  · by_cases k0 : a i = ⊥
    · have : j i = ⊥ := le_bot_iff.mp (k0 ▸ k)
      cases e <;> simp [k0,this]
    · cases e <;> simp [k,k.not_gt,k0]

lemma own_add (e : Bool) (p q : WithBot ℝ) (c : ℝ) :
    own e p q + (c:WithBot ℝ) = own e (p + (c:WithBot ℝ)) (q + (c:WithBot ℝ)) := by
  unfold own
  cases e <;> simp only [Bool.false_eq_true,ite_true,ite_false,add_lt_iff,add_le_iff] <;>
    split_ifs <;> simp

lemma own_le (e : Bool) (p q : WithBot ℝ) : own e p q ≤ max p q := by
  unfold own
  split_ifs <;> simp

lemma own_near (e : Bool) {p q p' q' t : WithBot ℝ} (hp : max p t = max p' t)
    (hq : max q t = max q' t) : max (own e p q) t = max (own e p' q') t := by
  cases e
  · exact pick_lt hp hq
  · exact pick_le hp hq

lemma part_site (e : Bool) : part e l a j l = own e (a l) (j l) + ((1:ℝ):WithBot ℝ) := by
  have h1 : ¬ (l = l-1 ∨ l = l+1) := by omega
  rw [← own_label]
  simp only [part,launchLab,launchArr,ite_eq_right h1,ite_true]
  split_ifs <;> simp

lemma part_next (e : Bool) {x : ℤ} (hx : x = l-1 ∨ x = l+1) :
    part e l a j x = if entry a j x < entry a j l then own e (a l) (j l) else own e (a x) (j x) := by
  have h1 : x ≠ l := by omega
  rw [← own_label,← own_label]
  simp only [part,launchLab,launchArr,ite_eq_left hx,ite_eq_right h1]
  by_cases k : entry a j x < entry a j l
  · simp only [ite_eq_left k,max_eq_right k.le]
  · simp only [ite_eq_right k,max_eq_left (not_lt.mp k)]

lemma part_far (e : Bool) {x : ℤ} (h1 : x ≠ l) (hx : ¬ (x = l-1 ∨ x = l+1)) :
    part e l a j x = own e (a x) (j x) := by
  rw [← own_label]
  simp only [part,launchLab,launchArr,ite_eq_right hx,ite_eq_right h1]

/-- One part of the launched array, continued from y, above the threshold. -/
lemma part_near (hl : l = 0 ∨ l = 1) (ha : Near t a a' h h') (hj : Near t j j' h h')
    (e : Bool) {x y : ℤ} (hy : y = x ∨ y = x-1) :
    max (part e l a j x + (h y:WithBot ℝ)) (t:WithBot ℝ) =
      max (part e l a' j' x + (h' y:WithBot ℝ)) (t:WithBot ℝ) := by
  by_cases h1 : x = l
  · subst h1
    have hs : Step x y 1 := ⟨x,hy,.inr ⟨x,hl,.inl ⟨rfl,by simp⟩⟩⟩
    have e1 (g : ℤ → ℝ) (r : WithBot ℝ) : r + ((1:ℝ):WithBot ℝ) + (g y:WithBot ℝ) =
        r + ((1+g y:ℝ):WithBot ℝ) := by rw [add_assoc,WithBot.coe_add]
    rw [part_site,part_site,e1,e1,own_add,own_add]
    exact own_near e (ha _ _ _ hs) (hj _ _ _ hs)
  have hs : Step x y 0 := ⟨x,hy,.inl ⟨rfl,rfl⟩⟩
  have a1 := ha _ _ _ hs
  have j1 := hj _ _ _ hs
  simp only [zero_add] at a1 j1
  by_cases hx : x = l-1 ∨ x = l+1
  · have hs2 : Step l y 0 := ⟨x,hy,.inr ⟨l,hl,.inr ⟨rfl,hx,rfl⟩⟩⟩
    have a2 := ha _ _ _ hs2
    have j2 := hj _ _ _ hs2
    simp only [zero_add] at a2 j2
    have m (g : ℤ → ℝ) (a j : ℤ → WithBot ℝ) : part e l a j x + (g y:WithBot ℝ) =
        if max (a x + (g y:WithBot ℝ)) (j x + (g y:WithBot ℝ)) <
          max (a l + (g y:WithBot ℝ)) (j l + (g y:WithBot ℝ))
        then own e (a l + (g y:WithBot ℝ)) (j l + (g y:WithBot ℝ))
        else own e (a x + (g y:WithBot ℝ)) (j x + (g y:WithBot ℝ)) := by
      rw [part_next e hx,← own_add,← own_add,max_add_add_right,max_add_add_right]
      by_cases k : entry a j x < entry a j l
      · rw [ite_eq_left k]; exact (ite_eq_left ((add_lt_iff (g y)).mpr k)).symm
      · rw [ite_eq_right k]; exact (ite_eq_right (mt (add_lt_iff (g y)).mp k)).symm
    have w {p q p' q' t : WithBot ℝ} (hp : max p t = max p' t) (hq : max q t = max q' t) :
        max (max p q) t = max (max p' q') t := by grind
    rw [m h a j,m h' a' j']
    exact pick_two (w a1 j1) (w a2 j2) (own_near e a1 j1) (own_near e a2 j2)
      (own_le ..) (own_le ..) (own_le ..)
  · rw [part_far e h1 hx,part_far e h1 hx,own_add,own_add]
    exact own_near e a1 j1

lemma after_near (hl : l = 0 ∨ l = 1) (ha : Near t a a' h h') (hj : Near t j j' h h') (y : ℤ) :
    max (after l a j y + (h y:WithBot ℝ)) (t:WithBot ℝ) =
      max (after l a' j' y + (h' y:WithBot ℝ)) (t:WithBot ℝ) := by
  have p1 := part_near hl ha hj false (x := y) (y := y) (.inl rfl)
  have p2 := part_near hl ha hj true (x := y+1) (y := y) (.inr (by ring))
  rw [after_part,after_part,← max_add_add_right,← max_add_add_right]
  grind

/-- The gain of the launch at l. -/
def gain (l : ℤ) (a j : ℤ → WithBot ℝ) (h : ℤ → ℝ) : ℝ :=
  WithBot.unbotD 0 (sSup (range fun y => after l a j y + (h y:WithBot ℝ)))

lemma after_finite (ha : {i | a i ≠ ⊥}.Finite) (hj : {i | j i ≠ ⊥}.Finite) :
    (range fun y => after l a j y + (h y:WithBot ℝ)).Finite := by
  have hS : ({i | a i ≠ ⊥} ∪ {i | j i ≠ ⊥} ∪ {l}).Finite := (ha.union hj).union (finite_singleton l)
  have key (y : ℤ) (hy : after l a j y ≠ ⊥) :
      ∃ i ∈ {i | a i ≠ ⊥} ∪ {i | j i ≠ ⊥} ∪ {l}, i-2 ≤ y ∧ y ≤ i+2 := by
    by_contra hc
    push Not at hc
    refine hy ?_
    have hb (x : ℤ) (h1 : y ≤ x) (h2 : x ≤ y+1) (e : Bool) : part e l a j x = ⊥ := by
      have hxl : x ≠ l := by
        rintro rfl
        have := hc x (.inr rfl) (by omega)
        omega
      have hnx : ¬ (x = l-1 ∨ x = l+1) := by
        intro hn
        have := hc l (.inr rfl) (by omega)
        omega
      have b1 : a x = ⊥ := by
        by_contra hh
        have := hc x (.inl (.inl hh)) (by omega)
        omega
      have b2 : j x = ⊥ := by
        by_contra hh
        have := hc x (.inl (.inr hh)) (by omega)
        omega
      rw [part_far e hxl hnx,b1,b2]
      exact le_bot_iff.mp ((own_le ..).trans (by simp))
    rw [after_part,hb y le_rfl (by omega),hb (y+1) (by omega) le_rfl,max_self]
  have hT : {y | after l a j y ≠ ⊥}.Finite :=
    (hS.biUnion fun i _ => finite_Icc (i-2) (i+2)).subset fun y hy => by
      obtain ⟨i,hi,h1,h2⟩ := key y hy
      exact mem_biUnion hi ⟨h1,h2⟩
  refine ((hT.image fun y => after l a j y + (h y:WithBot ℝ)).insert ⊥).subset ?_
  rintro _ ⟨y,rfl⟩
  by_cases hy : after l a j y = ⊥
  · exact .inl (by simp [hy])
  · exact .inr ⟨y,hy,rfl⟩

lemma after_present (h0 : a 0 ≠ ⊥) : ∃ y, after l a j y ≠ ⊥ := by
  have h1 : launchArr l (entry a j) 0 ≠ ⊥ := by
    have : entry a j 0 ≠ ⊥ := fun e => h0 (max_eq_bot.mp e).1
    unfold launchArr
    split_ifs with k1 k2
    · rw [← k1]
      exact WithBot.add_ne_bot.mpr ⟨this,by exact_mod_cast WithBot.coe_ne_bot (a := (1:ℝ))⟩
    · exact fun e => this (max_eq_bot.mp e).1
    · exact this
  by_cases k : launchLab l (entry a j) (label a j) 0 = some true
  · refine ⟨-1,fun e => h1 ?_⟩
    have := (max_eq_bot.mp e).2
    simpa [k] using this
  · refine ⟨0,fun e => h1 ?_⟩
    have := (max_eq_bot.mp e).1
    simpa [k] using this

/-- A finite supremum, cut below at a floor above the threshold. -/
lemma sup_near {f f' : ℤ → WithBot ℝ} (hf : (range f).Finite) (hf' : (range f').Finite)
    (h0 : ∃ y, f y ≠ ⊥) (h0' : ∃ y, f' y ≠ ⊥) (ht : t ≤ fl)
    (hn : ∀ y, max (f y) (t:WithBot ℝ) = max (f' y) (t:WithBot ℝ)) :
    max (WithBot.unbotD 0 (sSup (range f))) fl = max (WithBot.unbotD 0 (sSup (range f'))) fl := by
  have key {f f' : ℤ → WithBot ℝ} (hf : (range f).Finite) (hf' : (range f').Finite)
      (h0 : ∃ y, f y ≠ ⊥) (h0' : ∃ y, f' y ≠ ⊥)
      (hn : ∀ y, max (f y) (t:WithBot ℝ) = max (f' y) (t:WithBot ℝ)) :
      WithBot.unbotD 0 (sSup (range f)) ≤ max (WithBot.unbotD 0 (sSup (range f'))) fl := by
    obtain ⟨y,hy⟩ := (range_nonempty f).csSup_mem hf
    have hne : sSup (range f) ≠ ⊥ := by
      obtain ⟨z,hz⟩ := h0
      exact ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr hz).trans_le (le_csSup hf.bddAbove ⟨z,rfl⟩))
    have hne' : sSup (range f') ≠ ⊥ := by
      obtain ⟨z,hz⟩ := h0'
      exact ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr hz).trans_le (le_csSup hf'.bddAbove ⟨z,rfl⟩))
    obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp hne
    obtain ⟨m',hm'⟩ := WithBot.ne_bot_iff_exists.mp hne'
    have h1 : (m:WithBot ℝ) ≤ max (f' y) (t:WithBot ℝ) := by
      rw [← hn y,hy,← hm]; exact le_max_left _ _
    have h2 : f' y ≤ (m':WithBot ℝ) := by rw [hm']; exact le_csSup hf'.bddAbove ⟨y,rfl⟩
    have h3 : (m:WithBot ℝ) ≤ ((max m' t:ℝ):WithBot ℝ) := by
      rw [WithBot.coe_max]; exact h1.trans (max_le_max h2 le_rfl)
    rw [← hm,← hm']
    exact (WithBot.coe_le_coe.mp h3).trans (max_le_max le_rfl ht)
  exact le_antisymm (max_le (key hf hf' h0 h0' hn) (le_max_right _ _))
    (max_le (key hf' hf h0' h0 fun y => (hn y).symm) (le_max_right _ _))

theorem gain_near (hl : l = 0 ∨ l = 1) (ha : Near t a a' h h') (hj : Near t j j' h h')
    (fa : {i | a i ≠ ⊥}.Finite) (fj : {i | j i ≠ ⊥}.Finite)
    (fa' : {i | a' i ≠ ⊥}.Finite) (fj' : {i | j' i ≠ ⊥}.Finite)
    (h0 : a 0 ≠ ⊥) (h0' : a' 0 ≠ ⊥) (ht : t ≤ fl) :
    max (gain l a j h) fl = max (gain l a' j' h') fl := by
  have p {a j : ℤ → WithBot ℝ} {h : ℤ → ℝ} (h0 : a 0 ≠ ⊥) :
      ∃ y, after l a j y + (h y:WithBot ℝ) ≠ ⊥ := by
    obtain ⟨y,hy⟩ := after_present (l := l) (j := j) h0
    exact ⟨y,WithBot.add_ne_bot.mpr ⟨hy,WithBot.coe_ne_bot⟩⟩
  exact sup_near (after_finite fa fj) (after_finite fa' fj') (p h0) (p h0') ht
    (after_near hl ha hj)

/-- The capped integrand in normalized arrays, at the relative price β. -/
def core (L β : ℝ) (a j : ℤ → WithBot ℝ) (h : ℤ → ℝ) : ℝ :=
  let u := WithBot.unbotD 0 (entry a j 0)
  let w := WithBot.unbotD 0 (entry a j 1)
  if j 0 < a 0 ∧ a 1 < j 1 ∧ u ≠ w then
    min L (max (min u w + h (if u > w then 1 else 0) - max (gain 0 a j h) (max 0 β - L)) 0) +
      min L (max (min u w + h (if u > w then 0 else -1) - max (gain 1 a j h) (max 0 β - L)) 0)
  else 0

lemma step_cut {i y : ℤ} (hi : (i = 0 ∧ (y = 0 ∨ y = 1 ∨ y = -1)) ∨
    (i = 1 ∧ (y = 1 ∨ y = 0 ∨ y = -1))) : Step i y 0 := by
  rcases hi with ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩
  · exact ⟨0,by simp,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨1,by simp,.inr ⟨0,by simp,.inr ⟨rfl,by simp,rfl⟩⟩⟩
  · exact ⟨0,by simp,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨1,by simp,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨1,by simp,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨0,by simp,.inr ⟨1,by simp,.inr ⟨rfl,by simp,rfl⟩⟩⟩

/-- Entries at a cut site with a continuation above the threshold. -/
lemma near_cut (n : Near t a a' h h') {i y : ℤ} (hs : Step i y 0) {u : ℝ}
    (hu : a i = (u:WithBot ℝ)) (ht : t < u + h y) :
    ∃ u' : ℝ, a' i = (u':WithBot ℝ) ∧ u' + h' y = u + h y := by
  have := n i y 0 hs
  rw [hu,zero_add,zero_add,← WithBot.coe_add,← WithBot.coe_max,max_eq_left ht.le] at this
  cases k : a' i with
  | bot =>
    rw [k,WithBot.bot_add,max_eq_right bot_le,WithBot.coe_inj] at this
    exact absurd this ht.ne'
  | coe u' =>
    rw [k,← WithBot.coe_add,← WithBot.coe_max,WithBot.coe_inj] at this
    refine ⟨u',rfl,?_⟩
    rcases max_choice (u'+h' y) t with e | e <;> rw [e] at this
    · exact this.symm
    · exact absurd this ht.ne'

/-- A rival below an entry above the threshold stays below. -/
lemma near_rival (na : Near t a a' h h') (nj : Near t j j' h h') {i y : ℤ} (hs : Step i y 0)
    {u : ℝ} (hu : a i = (u:WithBot ℝ)) (ht : t < u + h y) (hr : j i < a i) : j' i < a' i := by
  obtain ⟨u',hu',he⟩ := near_cut na hs hu ht
  by_contra hc
  rw [hu',not_lt] at hc
  obtain ⟨v',hv'⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe u').trans_le hc))
  rw [← hv',WithBot.coe_le_coe] at hc
  obtain ⟨v,hv,he'⟩ := near_cut nj.symm hs hv'.symm (by linarith)
  rw [hv,hu,WithBot.coe_lt_coe] at hr
  linarith

lemma core_half {L β : ℝ} (hL : 0 < L) (ht : t < -L)
    (na : Near t a a' h h') (nj : Near t j j' h h')
    (fa : {i | a i ≠ ⊥}.Finite) (fj : {i | j i ≠ ⊥}.Finite)
    (fa' : {i | a' i ≠ ⊥}.Finite) (fj' : {i | j' i ≠ ⊥}.Finite)
    (hc : core L β a j h ≠ 0) : core L β a' j' h' = core L β a j h := by
  have hfl : t ≤ max 0 β - L := by linarith [le_max_left 0 β]
  set fl := max 0 β - L with hfl0
  have hcond : j 0 < a 0 ∧ a 1 < j 1 ∧
      WithBot.unbotD 0 (entry a j 0) ≠ WithBot.unbotD 0 (entry a j 1) := by
    by_contra hh
    exact hc (by simp only [core]; rw [ite_eq_right hh])
  obtain ⟨c1,c2,c3⟩ := hcond
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c1)
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c2)
  have eu : WithBot.unbotD 0 (entry a j 0) = u := by
    rw [entry,max_eq_left c1.le,← hu]; rfl
  have ew : WithBot.unbotD 0 (entry a j 1) = w := by
    rw [entry,max_eq_right c2.le,← hw]; rfl
  rw [eu,ew] at c3
  have form : core L β a j h =
      min L (max (min u w + h (if u > w then 1 else 0) - max (gain 0 a j h) fl) 0) +
        min L (max (min u w + h (if u > w then 0 else -1) - max (gain 1 a j h) fl) 0) := by
    simp only [core]
    rw [eu,ew,ite_eq_left ⟨c1,c2,c3⟩]
  -- a continuation with both entries above the floor
  obtain ⟨y,hy,hp⟩ : ∃ y : ℤ, (y = 0 ∨ y = 1 ∨ y = -1) ∧ fl < min u w + h y := by
    by_contra hh
    push Not at hh
    refine hc ?_
    have z (y : ℤ) (hy : y = 0 ∨ y = 1 ∨ y = -1) (g : ℝ) :
        min L (max (min u w + h y - max g fl) 0) = 0 := by
      rw [max_eq_right (by linarith [hh y hy,le_max_right g fl]),min_eq_right hL.le]
    rw [form,z _ (by split_ifs <;> simp),z _ (by split_ifs <;> simp),add_zero]
  have s0 {y : ℤ} (hy : y = 0 ∨ y = 1 ∨ y = -1) : Step 0 y 0 := step_cut (.inl ⟨rfl,hy⟩)
  have s1 {y : ℤ} (hy : y = 0 ∨ y = 1 ∨ y = -1) : Step 1 y 0 :=
    step_cut (.inr ⟨rfl,by tauto⟩)
  have p0 : t < u + h y := by linarith [min_le_left u w]
  have p1 : t < w + h y := by linarith [min_le_right u w]
  obtain ⟨u',hu',e0⟩ := near_cut na (s0 hy) hu.symm p0
  obtain ⟨w',hw',e1⟩ := near_cut nj (s1 hy) hw.symm p1
  have c1' := near_rival na nj (s0 hy) hu.symm p0 c1
  have c2' := near_rival nj na (s1 hy) hw.symm p1 c2
  have eu' : WithBot.unbotD 0 (entry a' j' 0) = u' := by
    rw [entry,max_eq_left c1'.le,hu']; rfl
  have ew' : WithBot.unbotD 0 (entry a' j' 1) = w' := by
    rw [entry,max_eq_right c2'.le,hw']; rfl
  have hd : u' - w' = u - w := by linarith
  have c3' : u' ≠ w' := fun e => c3 (by linarith)
  have hgt : (u' > w') ↔ (u > w) := by constructor <;> intro k <;> linarith
  -- one term
  have term (l : ℤ) (hl : l = 0 ∨ l = 1) (y : ℤ) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
      max (min u' w' + h' y - max (gain l a' j' h') fl) 0 =
        max (min u w + h y - max (gain l a j h) fl) 0 := by
    rw [← gain_near hl na nj fa fj fa' fj' (hu ▸ WithBot.coe_ne_bot)
      (hu' ▸ WithBot.coe_ne_bot) hfl]
    have hg := le_max_right (gain l a j h) fl
    have half {a a' j j' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {u w u' w' : ℝ}
        (na : Near t a a' h h') (nj : Near t j j' h h') (hu : a 0 = (u:WithBot ℝ))
        (hw : j 1 = (w:WithBot ℝ)) (hu' : a' 0 = (u':WithBot ℝ)) (hw' : j' 1 = (w':WithBot ℝ))
        (hh : fl < min u w + h y) : min u' w' + h' y = min u w + h y := by
      obtain ⟨u2,k1,k2⟩ := near_cut na (s0 hy) hu (by linarith [min_le_left u w])
      obtain ⟨w2,k3,k4⟩ := near_cut nj (s1 hy) hw (by linarith [min_le_right u w])
      rw [hu',WithBot.coe_inj] at k1
      rw [hw',WithBot.coe_inj] at k3
      subst k1 k3
      rw [← min_add_add_right,← min_add_add_right,k2,k4]
    by_cases k : fl < min u w + h y
    · rw [half na nj hu.symm hw.symm hu' hw' k]
    · by_cases k' : fl < min u' w' + h' y
      · rw [half na.symm nj.symm hu' hw' hu.symm hw.symm k']
      · rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  rw [form]
  simp only [core]
  rw [eu',ew',ite_eq_left ⟨c1',c2',c3'⟩,← hfl0]
  simp only [hgt]
  rw [term 0 (.inl rfl) _ (by split_ifs <;> simp),term 1 (.inr rfl) _ (by split_ifs <;> simp)]

/-- The capped integrand reads the option scores above t < −L only. -/
theorem core_near {L β : ℝ} (hL : 0 < L) (ht : t < -L)
    (na : Near t a a' h h') (nj : Near t j j' h h')
    (fa : {i | a i ≠ ⊥}.Finite) (fj : {i | j i ≠ ⊥}.Finite)
    (fa' : {i | a' i ≠ ⊥}.Finite) (fj' : {i | j' i ≠ ⊥}.Finite) :
    core L β a' j' h' = core L β a j h := by
  by_cases k : core L β a j h = 0
  · by_cases k' : core L β a' j' h' = 0
    · rw [k,k']
    · exact (core_half hL ht na.symm nj.symm fa' fj' fa fj k').symm
  · exact core_half hL ht na nj fa fj fa' fj' k

end TetrominoDeposition.Exchange.Windows
