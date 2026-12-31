/-
Le Chen. The two capped weights agree: translation of the price. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.WindowsNear
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open Function Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Exchange.Windows

open Shells PriceSample

variable {s s' : System} {V : WindowPair} {A : Bool → ℝ} {H L β b : ℝ} {J : Bool} {i l z : ℤ}

lemma arrival_finite (hs : s.Admissible) (J : Bool) : {i | s.arrival 0 J i ≠ ⊥}.Finite := by
  have hr := rest_pos hs
  have key (l : Ordered.Offers) : {i | dA s.counts s.bits (s.rest+0).toNNReal s.hor.toNNReal l
      (i+s.cut.2) ≠ ⊥}.Finite := by
    have hle : (s.rest+0).toNNReal ≤ s.hor.toNNReal :=
      Real.toNNReal_le_toNNReal (by unfold System.rest; linarith [hs.time.1])
    have hf := finite_iUnion fun k : Fin l.size =>
      Cell.starts_finite (b := Cell.marks s.bits) (y := l.site k) hs.good hle
    refine (hf.preimage (f := fun i => i+s.cut.2) (add_left_injective _).injOn).subset ?_
    intro i hi
    by_contra hc
    refine hi (Finset.sup_eq_bot_iff _ _ |>.mpr fun k _ => ?_)
    have : Cell.passage s.counts (Cell.marks s.bits) (s.rest+0).toNNReal s.hor.toNNReal
        (i+s.cut.2) (l.site k) = ⊥ := by
      by_contra hh
      exact hc (mem_iUnion.mpr ⟨k,hh⟩)
    unfold pval
    rw [this]
    rfl
  cases J with
  | true => exact key s.list
  | false =>
    have := key (single s.list)
    simp only [single_dA] at this
    exact this

lemma level_finite (hs : s.Admissible) (β : ℝ) (J : Bool) : {i | level s β J i ≠ ⊥}.Finite :=
  (arrival_finite hs J).subset fun _ hi he => hi (by unfold level; rw [he]; rfl)

/-- The launch and the displacement commute with a translation of the sites. -/
lemma after_shift {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (y : ℤ) :
    shiftArr (launchArr (l+z) F) (launchLab (l+z) F lab) (y+z) =
      shiftArr (launchArr l fun i => F (i+z)) (launchLab l (fun i => F (i+z)) fun i => lab (i+z)) y := by
  have e1 (y : ℤ) : launchArr (l+z) F (y+z) = launchArr l (fun i => F (i+z)) y := by
    unfold launchArr
    have c1 : (y+z = l+z) ↔ y = l := by omega
    have c2 : (y+z = l+z-1 ∨ y+z = l+z+1) ↔ (y = l-1 ∨ y = l+1) := by omega
    simp only [c1,c2]
  have e2 (y : ℤ) : launchLab (l+z) F lab (y+z) =
      launchLab l (fun i => F (i+z)) (fun i => lab (i+z)) y := by
    unfold launchLab
    have c2 : (y+z = l+z-1 ∨ y+z = l+z+1) ↔ (y = l-1 ∨ y = l+1) := by omega
    simp only [c2]
  unfold shiftArr
  rw [show y+z+1 = y+1+z by ring]
  simp only [e1,e2]

/-- The launch and the displacement commute with a common constant. -/
lemma after_const {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (c : ℝ) (y : ℤ) :
    shiftArr (launchArr l fun i => F i + (c:WithBot ℝ))
      (launchLab l (fun i => F i + (c:WithBot ℝ)) lab) y =
      shiftArr (launchArr l F) (launchLab l F lab) y + (c:WithBot ℝ) := by
  have e1 (y : ℤ) : launchArr l (fun i => F i + (c:WithBot ℝ)) y =
      launchArr l F y + (c:WithBot ℝ) := by
    unfold launchArr
    split_ifs
    · rw [add_right_comm]
    · rw [max_add_add_right]
    · rfl
  have e2 : launchLab l (fun i => F i + (c:WithBot ℝ)) lab = launchLab l F lab := by
    funext y
    unfold launchLab
    simp only [add_lt_iff]
  unfold shiftArr
  rw [e2,← max_add_add_right]
  congr 1
  · split_ifs
    · rfl
    · exact e1 y
  · split_ifs
    · exact e1 (y+1)
    · rfl

lemma sup_const {f : ℤ → WithBot ℝ} (hf : (range f).Finite) (c : ℝ) :
    sSup (range fun y => f y + (c:WithBot ℝ)) = sSup (range f) + (c:WithBot ℝ) := by
  obtain ⟨y,hy⟩ := (range_nonempty f).csSup_mem hf
  apply le_antisymm
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨x,rfl⟩
    exact (add_le_iff c).mpr (le_csSup hf.bddAbove ⟨x,rfl⟩)
  · rw [← hy]
    refine le_csSup ?_ ⟨y,rfl⟩
    refine ⟨sSup (range f) + (c:WithBot ℝ),?_⟩
    rintro _ ⟨x,rfl⟩
    exact (add_le_iff c).mpr (le_csSup hf.bddAbove ⟨x,rfl⟩)

/-- The price at which the two class maxima tie. -/
def tie (s : System) : ℝ := s.best true - s.best false

section One

variable (s) (b)

/-- The two arrivals and the mixed arrival in the integrand. -/
def raw (y : ℤ) : WithBot ℝ :=
  fArr s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b y

lemma level_true : level s 0 true i + ((s.best true:ℝ):WithBot ℝ) =
    dA s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list (i+s.cut.2) := by
  unfold level System.arrival
  rw [add_assoc,← WithBot.coe_add,add_zero s.rest]
  simp

lemma level_false : level s (b - tie s) false i + ((s.best true:ℝ):WithBot ℝ) =
    dJ s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list (i+s.cut.2) + (b:WithBot ℝ) := by
  unfold level System.arrival tie
  rw [add_assoc,← WithBot.coe_add,add_zero s.rest]
  congr 2
  ring

lemma raw_entry : raw s b (i+s.cut.2) =
    entry (level s 0 true) (level s (b - tie s) false) i + ((s.best true:ℝ):WithBot ℝ) := by
  rw [entry,← max_add_add_right,level_true,level_false]
  rfl

lemma raw_label : labAt s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b (i+s.cut.2) =
    label (level s 0 true) (level s (b - tie s) false) i := by
  have h1 : raw s b (i+s.cut.2) = ⊥ ↔
      max (level s 0 true i) (level s (b - tie s) false i) = ⊥ := by
    rw [raw_entry,WithBot.add_eq_bot]
    simp [entry]
  have h2 : dA s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list (i+s.cut.2) <
      dJ s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list (i+s.cut.2) + (b:WithBot ℝ) ↔
      level s 0 true i < level s (b - tie s) false i := by
    rw [← level_true,← level_false,add_lt_iff]
  unfold labAt label
  change (if raw s b (i+s.cut.2) = ⊥ then _ else _) = _
  simp only [h1,h2]

variable {s} {b}

lemma raw_gain (hs : s.Admissible) (h0 : level s 0 true 0 ≠ ⊥) :
    gVal s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b (l+s.cut.2) =
      gain l (level s 0 true) (level s (b - tie s) false) (cont s) + s.best true := by
  set a := level s 0 true
  set j := level s (b - tie s) false
  have hfin : (range fun y => after l a j y + (cont s y:WithBot ℝ)).Finite :=
    after_finite (level_finite hs _ _) (level_finite hs _ _)
  have e : (range fun y : ℤ => shiftArr
      (launchArr (l+s.cut.2) (fArr s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b))
      (launchLab (l+s.cut.2) (fArr s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b)
        (labAt s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b)) y +
      hMax s.counts s.bits s.rest.toNNReal y) =
      range fun y => (after l a j y + (cont s y:WithBot ℝ)) + ((s.best true:ℝ):WithBot ℝ) := by
    rw [← (Equiv.addRight s.cut.2).surjective.range_comp]
    congr 1
    funext y
    simp only [comp_apply,Equiv.coe_addRight]
    rw [after_shift]
    have e1 : (fun i => fArr s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b (i+s.cut.2)) =
        fun i => entry a j i + ((s.best true:ℝ):WithBot ℝ) := funext fun i => raw_entry s b
    have e2 : (fun i => labAt s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b (i+s.cut.2)) =
        label a j := funext fun i => raw_label s b
    have e3 : hMax s.counts s.bits s.rest.toNNReal (y+s.cut.2) = (cont s y:WithBot ℝ) := by
      rw [← exit_cont hs,System.exit,sub_zero]
    rw [e1,e2,e3,after_const,add_right_comm]
    rfl
  obtain ⟨y,hy⟩ := after_present (l := l) (j := j) h0
  have hne : sSup (range fun y => after l a j y + (cont s y:WithBot ℝ)) ≠ ⊥ :=
    ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr
      (WithBot.add_ne_bot.mpr ⟨hy,WithBot.coe_ne_bot (a := cont s y)⟩)).trans_le
        (le_csSup hfin.bddAbove ⟨y,rfl⟩))
  unfold gVal gain
  rw [e,sup_const hfin]
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hv]
  rfl

/-- The truncated integrand on its set of prices, in normalized arrays. -/
def priced (s : System) (L β : ℝ) : ℝ :=
  if |β| ≤ L then core L β (level s 0 true) (level s β false) (cont s) else 0

lemma integrand_priced (hs : s.Admissible) :
    (priceSet s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut).indicator
      (cappedInt s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut L) b =
      priced s L (b - tie s) := by
  set a := level s 0 true with ha
  set j := level s (b - tie s) false with hj
  set M := s.best true with hM
  have r0 : fArr s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b s.cut.2 =
      entry a j 0 + (M:WithBot ℝ) := by
    have := raw_entry s b (i := 0)
    rwa [zero_add] at this
  have r1 : fArr s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list b (s.cut.2+1) =
      entry a j 1 + (M:WithBot ℝ) := by
    have := raw_entry s b (i := 1)
    rwa [add_comm 1] at this
  have k0 : dJ s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut.2 + (b:WithBot ℝ) <
      dA s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut.2 ↔ j 0 < a 0 := by
    rw [← add_lt_iff (x := j 0) M,show j 0 + (M:WithBot ℝ) = _ from level_false s b,
      show a 0 + (M:WithBot ℝ) = _ from level_true s,zero_add]
  have k1 : dA s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list (s.cut.2+1) <
      dJ s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list (s.cut.2+1) + (b:WithBot ℝ) ↔
      a 1 < j 1 := by
    rw [← add_lt_iff (x := a 1) M,show j 1 + (M:WithBot ℝ) = _ from level_false s b,
      show a 1 + (M:WithBot ℝ) = _ from level_true s,add_comm 1]
  by_cases hc : j 0 < a 0 ∧ a 1 < j 1
  swap
  · rw [indicator_of_notMem (show b ∉ priceSet s.counts s.bits s.rest.toNNReal s.hor.toNNReal
      s.list s.cut from fun h => hc ⟨k0.mp h.1,k1.mp h.2.1⟩)]
    unfold priced
    split_ifs with h1
    · simp only [core]
      exact (ite_eq_right fun h => hc ⟨h.1,h.2.1⟩).symm
    · rfl
  obtain ⟨c0,c1⟩ := hc
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c0)
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt c1)
  have eu : entry a j 0 = (u:WithBot ℝ) := by rw [entry,max_eq_left c0.le,hu]
  have ew : entry a j 1 = (w:WithBot ℝ) := by rw [entry,max_eq_right c1.le,hw]
  have vu : uVal s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut b = u + M := by
    unfold uVal; rw [r0,eu]; rfl
  have vw : wVal s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut b = w + M := by
    unfold wVal; rw [r1,ew]; rfl
  have hmem : b ∈ priceSet s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut ↔ u ≠ w := by
    constructor
    · intro h
      have := h.2.2
      rw [vu,vw] at this
      exact fun e => this (by rw [e])
    · intro h
      refine ⟨k0.mpr c0,k1.mpr c1,?_⟩
      rw [vu,vw]
      exact fun e => h (by linarith)
  by_cases huw : u = w
  · rw [indicator_of_notMem fun h => hmem.mp h huw]
    unfold priced
    split_ifs with h1
    · simp only [core]
      rw [← ha,← hj,eu,ew]
      exact (ite_eq_right fun h => h.2.2 huw).symm
    · rfl
  rw [indicator_of_mem (hmem.mpr huw)]
  have cexit (i : ℤ) : WithBot.unbotD 0 (hMax s.counts s.bits s.rest.toNNReal (i+s.cut.2)) =
      cont s i := by rw [cont,System.exit,sub_zero]
  have g0 := raw_gain (l := 0) (b := b) hs (hu ▸ WithBot.coe_ne_bot : a 0 ≠ ⊥)
  have g1 := raw_gain (l := 1) (b := b) hs (hu ▸ WithBot.coe_ne_bot : a 0 ≠ ⊥)
  rw [zero_add] at g0
  rw [add_comm 1] at g1
  have hd : deltaVal s.counts s.bits s.hor.toNNReal s.list = tie s := rfl
  have hgt : (u+M > w+M) ↔ (u > w) := by constructor <;> intro k <;> linarith
  have h1 : WithBot.unbotD 0 (hMax s.counts s.bits s.rest.toNNReal
      (czVal s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut b)) =
      cont s (if u > w then 1 else 0) := by
    unfold czVal
    rw [vu,vw,← cexit]
    simp only [hgt]
    split_ifs
    · rw [add_comm 1]
    · rw [zero_add]
  have h2 : WithBot.unbotD 0 (hMax s.counts s.bits s.rest.toNNReal
      (cz1Val s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut b)) =
      cont s (if u > w then 0 else -1) := by
    unfold cz1Val
    rw [vu,vw,← cexit]
    simp only [hgt]
    split_ifs
    · rw [zero_add]
    · rw [neg_add_eq_sub]
  have hfl : max (mAVal s.counts s.bits s.hor.toNNReal s.list)
      (mJVal s.counts s.bits s.hor.toNNReal s.list + b) - L = (max 0 (b - tie s) - L) + M := by
    have : max (mAVal s.counts s.bits s.hor.toNNReal s.list)
        (mJVal s.counts s.bits s.hor.toNNReal s.list + b) = max (0+M) ((b - tie s)+M) := by
      congr 1
      · rw [zero_add]; rfl
      · change s.best false + b = _
        unfold tie; ring
    rw [this,max_add_add_right]; ring
  have t1 (x g : ℝ) : min (u+M) (w+M) + x - max (g+M) ((max 0 (b - tie s) - L)+M) =
      min u w + x - max g (max 0 (b - tie s) - L) := by
    rw [min_add_add_right,max_add_add_right]; ring
  unfold cappedInt priced
  rw [hd]
  split_ifs with h3
  · simp only
    rw [vu,vw,h1,h2,g0,g1,hfl,t1,t1]
    simp only [core]
    rw [← ha,← hj,eu,ew]
    exact (ite_eq_left ⟨c0,c1,huw⟩).symm
  · rfl

end One

/-- The set of prices is measurable: an interval without at most one point. -/
lemma prices_meas (s : System) :
    MeasurableSet (priceSet s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut) := by
  set dj := dJ s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list
  set da := dA s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list
  have mono (x : WithBot ℝ) {b c : ℝ} (h : b ≤ c) : x + (b:WithBot ℝ) ≤ x + (c:WithBot ℝ) := by
    gcongr
  have m1 : MeasurableSet {b : ℝ | dj s.cut.2 + (b:WithBot ℝ) < da s.cut.2} :=
    (IsLowerSet.ordConnected fun _ _ h hb => (mono _ h).trans_lt hb).measurableSet
  have m2 : MeasurableSet {b : ℝ | da (s.cut.2+1) < dj (s.cut.2+1) + (b:WithBot ℝ)} :=
    (IsUpperSet.ordConnected fun _ _ h hb => lt_of_lt_of_le hb (mono _ h)).measurableSet
  set S := {b : ℝ | dj s.cut.2 + (b:WithBot ℝ) < da s.cut.2} ∩
    {b : ℝ | da (s.cut.2+1) < dj (s.cut.2+1) + (b:WithBot ℝ)}
  set u := uVal s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut
  set w := wVal s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut
  have hS : (S ∩ {b | u b = w b}).Subsingleton := by
    have val {b : ℝ} (hb : b ∈ S) : u b = WithBot.unbotD 0 (da s.cut.2) ∧
        w b = WithBot.unbotD 0 (dj (s.cut.2+1)) + b := by
      constructor
      · change WithBot.unbotD 0 (max (da s.cut.2) (dj s.cut.2 + (b:WithBot ℝ))) = _
        rw [max_eq_left hb.1.le]
      · change WithBot.unbotD 0 (max (da (s.cut.2+1)) (dj (s.cut.2+1) + (b:WithBot ℝ))) = _
        rw [max_eq_right hb.2.le]
        have h2 : dj (s.cut.2+1) ≠ ⊥ := by
          intro e
          have := hb.2
          rw [mem_ofPred_eq,e] at this
          simp at this
        obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h2
        rw [← hv]
        rfl
    rintro b ⟨hb,he⟩ c ⟨hc,hf⟩
    rw [mem_ofPred_eq,(val hb).1,(val hb).2] at he
    rw [mem_ofPred_eq,(val hc).1,(val hc).2] at hf
    linarith
  have e : priceSet s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut =
      S \ (S ∩ {b | u b = w b}) := by
    ext b
    constructor
    · exact fun h => ⟨⟨h.1,h.2.1⟩,fun k => h.2.2 k.2⟩
    · exact fun h => ⟨h.1.1,h.1.2,fun k => h.2 ⟨h.1,k⟩⟩
  rw [e]
  exact (m1.inter m2).diff hS.finite.measurableSet

/-- X^L is the integral of the normalized integrand over relative prices. -/
lemma capped_priced (hs : s.Admissible) (L : ℝ) : s.capped L = ∫ β, priced s L β := by
  unfold System.capped
  rw [← integral_indicator (prices_meas s)]
  simp only [integrand_priced hs]
  exact integral_sub_right_eq_self _ _

/-- The first conclusion of L:tt-windows. -/
theorem Match.capped (h : Match s s' V L A H) : s'.capped L = s.capped L := by
  rw [capped_priced h.good,capped_priced h.good']
  congr 1
  funext β
  unfold priced
  split_ifs with hb
  · obtain ⟨b1,b2⟩ := abs_le.mp hb
    have hL := h.pos
    exact core_near (t := -(3*L)) hL (by linarith) (level_near h (by linarith) true)
      (level_near h (by linarith) false) (level_finite h.good _ _) (level_finite h.good _ _)
      (level_finite h.good' _ _) (level_finite h.good' _ _)
  · rfl

end TetrominoDeposition.Exchange.Windows
