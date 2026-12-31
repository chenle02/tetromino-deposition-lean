/-
Le Chen. A part of the proof. The coupled families of clocks on the four strips, and the
pair of clocks with the launches of the strips only. A test on the trimmed pair reads the
strips at every point, and agrees with the test on the pair almost surely. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchChangesTarget
public import TetrominoDeposition.Exchange.MatchCoupled
public import TetrominoDeposition.Exchange.MatchPaste
import TetrominoDeposition.Shells.Insertion.ReadMap

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Lines Shells.Insertion Shells.Insertion.Split
open Shells.Variables (Scales side)
open Shells.Fresh (regular_iff Channel Simple Jump)
open Cell (AxisZ Tag stored)
open Graphical (Counts)

/-- The clock without launches. -/
def blank : Clock := ⟨(0,0),by
  have hj (p : Tag) (t : NNReal) : ¬ Jump 0 p t := fun h => (h.2 0 h.1).false
  have hs : Simple 0 :=
    { channel := fun p => ⟨rfl,monotone_const,fun t => .of_forall fun _ => rfl,
        fun t _ => .of_forall fun _ => .inl rfl⟩
      apart := fun p q t h _ => (hj p t h).elim
      finite := fun p T => finite_empty.subset fun t ht => (hj p t ht.2).elim }
  exact regular_iff.mpr ⟨hs.half,hs.half⟩⟩

lemma blank_quiet (t : ℝ) (z : Tag) : ¬ Launch blank.1 t z := by
  rw [Fresh.launch_jump blank.2]
  split_ifs <;> exact fun h => (h.2 0 h.1).false

/-- The launches at the times a < |t| ≤ b only. -/
def keep (a b : NNReal) (h : a ≤ b) (X : Clock) : Clock :=
  paste true a b h (paste false a b h blank X) X

lemma keep_meas {a b : NNReal} (h : a ≤ b) : Measurable (keep a b h) :=
  (paste_meas true h).comp (((paste_meas false h).comp
    (measurable_const.prodMk measurable_id)).prodMk measurable_id)

lemma keep_launch {a b : NNReal} (h : a ≤ b) (X : Clock) (t : ℝ) (z : Tag) :
    Launch (keep a b h X).1 t z ↔ ((a:ℝ) < |t| ∧ |t| ≤ b) ∧ Launch X.1 t z := by
  have ha := a.coe_nonneg
  rw [keep,paste_launch,paste_launch]
  simp only [InStrip,ite_true,Bool.false_eq_true,ite_false]
  have hb := blank_quiet t z
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hn : ¬ ((a:ℝ) < -t ∧ -t ≤ b) := fun k => by linarith [k.1]
    rw [ite_eq_right hn]
    split_ifs with hs
    · simp [hs]
    · simp [hs,hb]
  · rw [abs_of_nonpos ht]
    have hn : ¬ ((a:ℝ) < t ∧ t ≤ b) := fun k => by linarith [k.1]
    rw [ite_eq_right hn]
    split_ifs with hs
    · simp [hs]
    · simp [hs,hb]

variable {read : Reader} {b : Band} {o : Origin}

/-- A clock with fewer launches fits as well. -/
lemma fits_less (he : Extraction read) {X Y X' Y' : Clock} (h : Fits read b o X.1 Y.1)
    (hX : ∀ t z, Launch X'.1 t z → Launch X.1 t z) (hY : ∀ t z, Launch Y'.1 t z → Launch Y.1 t z) :
    Fits read b o X'.1 Y'.1 := by
  obtain ⟨h0,⟨h1,h2⟩,h3,h4⟩ := h
  refine ⟨(free_iff he Y'.2 X'.2).2 fun t z w k1 k2 =>
      (free_iff he Y.2 X.2).1 h0 t z w (hY _ _ k1) (hX _ _ k2),
    ⟨(still_iff he X'.2).2 fun z k => (still_iff he X.2).1 h1 z (hX _ _ k),
      (still_iff he X'.2).2 fun z k => (still_iff he X.2).1 h2 z (hX _ _ k)⟩,
    (still_iff he Y'.2).2 fun z k => (still_iff he Y.2).1 h3 z (hY _ _ k),
    (still_iff he Y'.2).2 fun z k => (still_iff he Y.2).1 h4 z (hY _ _ k)⟩

/-- The two outer strips, where an assignment has the exterior copy. -/
def Outer (i : Fin 4) : Prop := i = 0 ∨ i = 3

instance : DecidablePred Outer := fun i => inferInstanceAs (Decidable (i = 0 ∨ i = 3))

/-- The box of the hole. -/
abbrev core (S : Scales) (r D : ℝ) : Band := box (-r) r (D*S.W r)

/-- The family of clocks on the strip i with the clocks of the copy l there. The index is the
exterior copy of the assignment in the inner strips, and has no effect in the outer ones. -/
def fam (S : Scales) (r D : ℝ) (i : Fin 4) (l : Bool) (X : Clock × Clock) (k : Bool) : Clock :=
  if Outer i then side l X else glued reader (core S r D) (-r,0) X k l

/-- The closed strip i with the sites |x| ≤ x. -/
abbrev slab (r x : ℝ) (i : Fin 4) : Diameter.Region :=
  ⟨stripStart r i,stripStart r i+stripSpan i*r,siteWindow 0 x⟩

lemma strip_lt {r : ℝ} (hr : 0 < r) (i : Fin 4) :
    stripStart r i < stripStart r i+stripSpan i*r := by
  fin_cases i <;> simp [stripStart,stripSpan] <;> linarith

/-- The times of the strips. -/
lemma strip_times {r t : ℝ} (hr : 0 < r) {i : Fin 4}
    (ht : t ∈ Icc (stripStart r i) (stripStart r i+stripSpan i*r)) :
    (r/2 ≤ |t| ∧ |t| ≤ 2*r) ∧ (Outer i → r ≤ |t|) ∧ (¬ Outer i → |t| ≤ r) := by
  obtain ⟨h1,h2⟩ := ht
  fin_cases i <;> simp [stripStart,stripSpan,Outer] at h1 h2 ⊢
  · rw [abs_of_nonpos (by linarith)]; constructor <;> [constructor; skip] <;> linarith
  · rw [abs_of_nonpos (by linarith)]; constructor <;> [constructor; skip] <;> linarith
  · rw [abs_of_nonneg (by linarith)]; constructor <;> [constructor; skip] <;> linarith
  · rw [abs_of_nonneg (by linarith)]; constructor <;> [constructor; skip] <;> linarith

variable {S : Scales} {r D : ℝ}

lemma core_pos (hr : 0 < r) : 0 < (core S r D).span := by change 0 < r - -r; linarith

lemma fam_meas (hr : 0 < r) (i : Fin 4) (l : Bool) : Measurable (fam S r D i l) := by
  refine Measurable.of_eval fun k => ?_
  unfold fam
  split_ifs
  · exact side_meas l
  · exact glued_meas reader_extract (core_pos hr) k l

/-- The launches of an assignment in the glued form. -/
lemma glued_launch (hr : 0 < r) {X : Clock × Clock} {k l : Bool}
    (h : k ≠ l → Fits reader (core S r D) (-r,0) (side l X).1 (side k X).1) (t : ℝ) (z : Tag) :
    Launch (glued reader (core S r D) (-r,0) X k l).1 t z ↔
      if |t| < r ∧ |(z.1:ℝ)| ≤ D*S.W r then Launch (side l X).1 t z
        else Launch (side k X).1 t z := by
  unfold glued
  by_cases hk : k = l
  · subst hk
    simp
  · rw [ite_eq_right hk]
    have hi : Inside (core S r D) (-r,0) t z.1 ↔ |t| < r ∧ |(z.1:ℝ)| ≤ D*S.W r := by
      unfold Inside
      rw [abs_lt,sub_zero,box_sites]
      have e : -r+(core S r D).span = r := by change -r+(r - -r) = r; ring
      simp only [e]
      rfl
    have := join_launch reader_extract (core_pos hr) (h hk) t z
    rw [hi] at this
    split_ifs with hs
    exacts [this.1 hs,this.2 hs]

lemma hole_iff (hr : 0 < r) {t : ℝ} (ht : 0 < |t|) (z : Tag) :
    |t| ≤ hole S r D 1 z ↔ |t| ≤ r ∧ |(z.1:ℝ)| ≤ D*S.W r := by
  unfold hole
  rw [one_mul]
  split_ifs with h
  · rw [Real.coe_toNNReal _ hr.le]; simp [h]
  · simp only [NNReal.coe_zero,h,and_false,iff_false,not_le]
    exact ht

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} {θ : Measure Clock}
  [IsProbabilityMeasure θ] (h : MarkedClocks α P N B)
  (hθ : θ.map Subtype.val = (P.prod P).map (Prod.map (stored N B) (stored N B)))

include h hθ

/-- A constant family is coupled on every strip. -/
theorem constant_coupled {c : Band} {q : Origin} (hc : 0 < c.span) :
    Coupled (θ.map fun X (_ : Bool) => X)
      ((P.prod P).map (Prod.map (stored N B) (stored N B))) (strip c q) := by
  have he := reader_extract
  have hm : Measurable fun (X : Clock) (_ : Bool) => X := Measurable.of_eval fun _ => measurable_id
  have hs := shared (ν := θ) h he hc q hθ hm fun _ => Measure.map_id
  have hl : (θ.map fun X (_ : Bool) => X) = (θ.prod θ).map
      fun w (_ : Bool) => join reader c q w.1 w.2 := by
    conv_lhs => rw [← join_law h he hc q hθ]
    rw [Measure.map_map hm (join_meas he hc)]
    rfl
  rw [hl]
  exact hs

/-- Every family is coupled on its strip, at the sites of the box. -/
theorem fam_coupled (hr : 0 < r) {x : ℝ} (hx : x ≤ D*S.W r) (i : Fin 4) (l : Bool) :
    Coupled ((θ.prod θ).map (fam S r D i l))
      ((P.prod P).map (Prod.map (stored N B) (stored N B))) (slab r x i) := by
  have hc : 0 < (box (stripStart r i) (stripStart r i+stripSpan i*r) x).span :=
    sub_pos.2 (strip_lt hr i)
  by_cases ho : Outer i
  · have e : fam S r D i l = (fun Y (_ : Bool) => Y) ∘ fun X : Clock × Clock => side l X := by
      funext X k; simp [fam,ho]
    have hm : Measurable fun (Y : Clock) (_ : Bool) => Y :=
      Measurable.of_eval fun _ => measurable_id
    have hk := constant_coupled h hθ (q := (stripStart r i,0)) hc
    rw [box_strip] at hk
    rw [e,← Measure.map_map hm (side_meas l),(side_law l).map_eq]
    exact hk
  · have e : fam S r D i l = fun X k => glued reader (core S r D) (-r,0) X k l := by
      funext X k; simp [fam,ho]
    have hs := box_strip (stripStart r i) (stripStart r i+stripSpan i*r) x
    rw [e]
    change Coupled _ _ (Diameter.Region.mk _ _ _)
    rw [← hs]
    refine glued_coupled h reader_extract hθ (core_pos hr) hc (fun t j ht => ?_) l
    obtain ⟨⟨k1,k2⟩,k3⟩ := ht
    change j-0 ∈ (box _ _ x).sites at k3
    rw [sub_zero,box_sites] at k3
    have hb : -r ≤ stripStart r i ∧ stripStart r i+stripSpan i*r ≤ r := by
      fin_cases i <;> simp [stripStart,stripSpan,Outer] at ho ⊢ <;> (try constructor) <;> linarith
    refine ⟨⟨hb.1.trans_lt k1,?_⟩,?_⟩
    · change t < stripStart r i+(stripStart r i+stripSpan i*r-stripStart r i) at k2
      change t < -r+(r - -r)
      linarith [hb.2]
    · change j-0 ∈ (core S r D).sites
      rw [sub_zero,box_sites]
      exact k3.trans hx

/-- What holds for almost every pair: no launch at the faces of the strips, and joins. -/
structure Calm (S : Scales) (r D : ℝ) (X : Clock × Clock) : Prop where
  fits : ∀ k l, k ≠ l → Fits reader (core S r D) (-r,0) (side l X).1 (side k X).1
  quiet : ∀ k t, |t| = r ∨ |t| = r/2 → ∀ z, ¬ Launch (side k X).1 t z

omit h hθ [IsProbabilityMeasure P] [IsProbabilityMeasure θ] in
private lemma still_faces {x : ℝ} {b : Band} (hb : b.span = 2*x) {X : Clock}
    (h : Still reader (-x) X.1 ∧ Still reader (-x+b.span) X.1) {t : ℝ} (ht : |t| = x) (z : Tag) :
    ¬ Launch X.1 t z := by
  rw [hb,show -x+2*x = x by ring] at h
  rcases abs_cases t with ⟨e,-⟩ | ⟨e,-⟩
  · rw [show t = x by linarith]; exact (still_iff reader_extract X.2).1 h.2 z
  · rw [show t = -x by linarith]; exact (still_iff reader_extract X.2).1 h.1 z

theorem calm_ae : ∀ᵐ X ∂θ.prod θ, Calm S r D X := by
  have he := reader_extract
  have f (k l : Bool) : ∀ᵐ X ∂θ.prod θ,
      k ≠ l → Fits reader (core S r D) (-r,0) (side l X).1 (side k X).1 := by
    by_cases hk : k = l
    · exact .of_forall fun X g => (g hk).elim
    · exact ((sides_law hk).quasiMeasurePreserving.ae (fits_ae h he _ _ hθ)).mono fun X g _ => g
  have f1 := fits_ae h he (core S r D) (-r,0) hθ
  have f2 := fits_ae h he (box (-(r/2)) (r/2) 0) (-(r/2),0) hθ
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 (f k),f1,f2] with X g g1 g2
  refine ⟨g,fun k t ht z => ?_⟩
  have e1 : (core S r D).span = 2*r := by change r - -r = _; ring
  have e2 : (box (-(r/2)) (r/2) 0).span = 2*(r/2) := by change r/2 - -(r/2) = _; ring
  rcases ht with ht | ht <;> cases k
  · exact still_faces e1 g1.2.2 ht z
  · exact still_faces e1 g1.2.1 ht z
  · exact still_faces e2 g2.2.2 ht z
  · exact still_faces e2 g2.2.1 ht z

end Law

/-- On its strip a family has the launches of the assignments. -/
theorem fam_launch (hr : 0 < r) {X : Clock × Clock} (hX : Calm S r D X) (i : Fin 4)
    (k k' : Bool) {t : ℝ} (ht : t ∈ Icc (stripStart r i) (stripStart r i+stripSpan i*r))
    (z : Tag) : Launch (fam S r D i (owner i k k') X k).1 t z ↔
      Launch (assigned S r D (values X) k k') t z := by
  have hc (k : Bool) : Counted (side k (values X)) := by
    cases k
    exacts [counted X.2.2,counted X.1.2]
  have hs (k : Bool) : side k (values X) = (side k X).1 := by cases k <;> rfl
  obtain ⟨h0,h1,h2⟩ := strip_times hr ht
  rw [assigned_launch hc,hs,hs]
  simp only [hole_iff hr (by linarith [h0.1] : 0 < |t|)]
  by_cases ho : Outer i
  · have e : fam S r D i (owner i k k') X k = side k X := by
      rw [fam,ite_eq_left ho,owner,ite_eq_left (show i = 0 ∨ i = 3 from ho)]
    rw [e]
    split_ifs with hh
    · have hr' := le_antisymm hh.1 (h1 ho)
      exact iff_of_false (hX.quiet k t (.inl hr') z) (hX.quiet k' t (.inl hr') z)
    · exact Iff.rfl
  · have e : fam S r D i (owner i k k') X k =
        glued reader (core S r D) (-r,0) X k k' := by
      rw [fam,ite_eq_right ho,owner,ite_eq_right (show ¬ (i = 0 ∨ i = 3) from ho)]
    rw [e,glued_launch hr (hX.fits k k')]
    by_cases hr' : |t| = r
    · have q := fun k => hX.quiet k t (.inl hr') z
      split_ifs <;> exact iff_of_false (q _) (q _)
    · have hlt : |t| < r := (h2 ho).lt_of_ne hr'
      simp only [hlt,hlt.le,true_and]

/-- On its strip, at the sites of the box, a family has the launches of the copy l. -/
theorem fam_agree (hr : 0 < r) {X : Clock × Clock} (hX : Calm S r D X) {x : ℝ}
    (hx : x ≤ D*S.W r) (i : Fin 4) (l k : Bool) :
    Agree (slab r x i) (fam S r D i l X k).1 (side l X).1 := by
  intro t ht z hz
  unfold fam
  split_ifs with ho
  · exact Iff.rfl
  · rw [glued_launch hr (hX.fits k l)]
    have hz' : |(z.1:ℝ)| ≤ D*S.W r := by
      change |(z.1:ℝ)-0| ≤ x at hz
      rw [sub_zero] at hz
      exact hz.trans hx
    split_ifs with hs
    · exact Iff.rfl
    · have hr' : |t| = r := le_antisymm ((strip_times hr ht).2.2 ho)
        (not_lt.1 fun g => hs ⟨g,hz'⟩)
      exact iff_of_false (hX.quiet k t (.inl hr') z) (hX.quiet l t (.inl hr') z)

lemma half_le (hr : 0 < r) : (r/2).toNNReal ≤ (2*r).toNNReal :=
  Real.toNNReal_le_toNNReal (by linarith)

/-- The pair with the launches at r/2 < |t| ≤ 2r only. -/
def trim (r : ℝ) (hr : 0 < r) (X : Clock × Clock) : Clock × Clock :=
  (keep _ _ (half_le hr) X.1,keep _ _ (half_le hr) X.2)

lemma trim_meas (hr : 0 < r) : Measurable (trim r hr) :=
  ((keep_meas _).comp measurable_fst).prodMk ((keep_meas _).comp measurable_snd)

lemma trim_launch (hr : 0 < r) (X : Clock × Clock) (k : Bool) (t : ℝ) (z : Tag) :
    Launch (side k (trim r hr X)).1 t z ↔
      (r/2 < |t| ∧ |t| ≤ 2*r) ∧ Launch (side k X).1 t z := by
  have e : side k (trim r hr X) = keep _ _ (half_le hr) (side k X) := by cases k <;> rfl
  rw [e,keep_launch,Real.coe_toNNReal _ (by linarith),Real.coe_toNNReal _ (by linarith)]

/-- The trimmed pair reads the strips, at every point. -/
theorem trim_same (hr : 0 < r) {X Y : Clock × Clock} (h : SameStrips r X Y) :
    trim r hr X = trim r hr Y := by
  refine clock_ext fun k t z => ?_
  rw [trim_launch,trim_launch]
  exact and_congr_right fun ht => h k t ht.1.le ht.2 z

/-- A family of the trimmed pair is that of the pair on its strip. -/
theorem trim_agree (hr : 0 < r) {X : Clock × Clock} (hX : Calm S r D X) (i : Fin 4)
    (l k : Bool) : Agree ⟨stripStart r i,stripStart r i+stripSpan i*r,univ⟩
      (fam S r D i l (trim r hr X) k).1 (fam S r D i l X k).1 := by
  intro t ht z _
  obtain ⟨⟨h1,h2⟩,-,-⟩ := strip_times hr ht
  have key (k : Bool) : Launch (side k (trim r hr X)).1 t z ↔ Launch (side k X).1 t z := by
    rw [trim_launch]
    refine ⟨fun g => g.2,fun g => ⟨⟨h1.lt_of_ne fun e => ?_,h2⟩,g⟩⟩
    exact hX.quiet k t (.inr e.symm) z g
  unfold fam
  split_ifs with ho
  · exact key l
  · have less (k : Bool) (t : ℝ) (z : Tag) (g : Launch (side k (trim r hr X)).1 t z) :=
      ((trim_launch hr X k t z).1 g).2
    rw [glued_launch hr (hX.fits k l),glued_launch hr fun hk =>
      fits_less reader_extract (hX.fits k l hk) (less l) (less k)]
    split_ifs
    exacts [key l,key k]

end TetrominoDeposition.Exchange.Match
