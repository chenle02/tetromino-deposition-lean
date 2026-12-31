/-
Le Chen. Deterministic part. The size of the price weight and the slacks at a
contributing price, from the differences of the continuation near the cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsPaths
public import TetrominoDeposition.Exchange.PriceTable.CappedLe

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample PriceTable
open Graphical (Counts good Time)

variable {n : Counts} {b : Cell.Bits} {r hor : Time} {l : Ordered.Offers} {o : Cut}
  {L R ρ bp : ℝ}

lemma layer_mono {s t : ℝ} (h : s ≤ t) : before s ≤ before t := by
  rcases h.lt_or_eq with h | rfl
  · exact Prod.Lex.le_iff.mpr (.inl h)
  · exact le_rfl

/-- The free continuation as a real number. -/
def cont (n : Counts) (b : Cell.Bits) (r : Time) (y : ℤ) : ℝ := WithBot.unbotD 0 (hMax n b r y)

lemma cont_coe (hn : good n) (y : ℤ) : hMax n b r y = ((cont n b r y : ℝ) : WithBot ℝ) := by
  have h0 : hMax n b r y ≠ ⊥ := sMax_ne_bot_of_good (hor := r) hn y
  unfold cont
  cases h1 : hMax n b r y with
  | bot => exact absurd h1 h0
  | coe q => rfl

/-- The two arrivals at a cut with a price, and all that is read from them. -/
structure Read (n : Counts) (b : Cell.Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut)
    (bp a j : ℝ) : Prop where
  first : dA n b r hor l o.2 = a
  second : dJ n b r hor l (o.2+1) = j
  left : fArr n b r hor l bp o.2 = a
  right : fArr n b r hor l bp (o.2+1) = ((j+bp : ℝ) : WithBot ℝ)
  labA : labAt n b r hor l bp o.2 = some true
  labJ : labAt n b r hor l bp (o.2+1) = some false
  u : uVal n b r hor l o bp = a
  w : wVal n b r hor l o bp = j+bp
  ne : a ≠ j+bp

lemma price_read (hb : bp ∈ priceSet n b r hor l o) : ∃ a j : ℝ, Read n b r hor l o bp a j := by
  obtain ⟨h1,h2,h3⟩ := hb
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h1)
  obtain ⟨j,hj⟩ := WithBot.ne_bot_iff_exists.mp (show dJ n b r hor l (o.2+1) ≠ ⊥ from fun e => by
    rw [e,WithBot.bot_add] at h2
    exact absurd h2 not_lt_bot)
  have hF : fArr n b r hor l bp o.2 = a := by unfold fArr; rw [max_eq_left h1.le,ha]
  have hG : fArr n b r hor l bp (o.2+1) = ((j+bp : ℝ) : WithBot ℝ) := by
    unfold fArr; rw [max_eq_right h2.le,← hj,WithBot.coe_add]
  have hu : uVal n b r hor l o bp = a := by simp [uVal,hF]
  have hw : wVal n b r hor l o bp = j+bp := by simp only [wVal,hG]; rfl
  exact ⟨a,j,ha.symm,hj.symm,hF,hG,by simp [labAt,hF,h1.not_gt],by simp [labAt,hG,h2],hu,hw,
    by rw [← hu,← hw]; exact h3⟩

/-- The two gains, at launches at z and z+1. -/
def gainA (n : Counts) (b : Cell.Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) (bp : ℝ) : ℝ :=
  min (uVal n b r hor l o bp) (wVal n b r hor l o bp) + cont n b r (czVal n b r hor l o bp) -
    gVal n b r hor l bp o.2

def gainB (n : Counts) (b : Cell.Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) (bp : ℝ) : ℝ :=
  min (uVal n b r hor l o bp) (wVal n b r hor l o bp) + cont n b r (cz1Val n b r hor l o bp) -
    gVal n b r hor l bp (o.2+1)

lemma price_gains : priceInt n b r hor l o bp =
    max (gainA n b r hor l o bp) 0 + max (gainB n b r hor l o bp) 0 := rfl

/-- The missing sites are among z-1, z, z+1. -/
lemma missing_near : (czVal n b r hor l o bp = o.2 ∨ czVal n b r hor l o bp = o.2+1) ∧
    (cz1Val n b r hor l o bp = o.2-1 ∨ cz1Val n b r hor l o bp = o.2) := by
  unfold czVal cz1Val
  constructor <;> split_ifs <;> simp

/-- The differences of the continuation at z-1, z, z+1. -/
def Flat (n : Counts) (b : Cell.Bits) (r : Time) (z : ℤ) (ρ : ℝ) : Prop :=
  |cont n b r (z-1) - cont n b r z| ≤ ρ ∧ |cont n b r z - cont n b r (z+1)| ≤ ρ

/-- Each gain is at most 2ρ, and is positive only for nearly equal scores. -/
lemma gains_le (hn : good n) {a j : ℝ} (h : Read n b r hor l o bp a j) (hF : Flat n b r o.2 ρ) :
    (gainA n b r hor l o bp ≤ 2*ρ ∧ gainB n b r hor l o bp ≤ 2*ρ) ∧
      (0 < gainA n b r hor l o bp ∨ 0 < gainB n b r hor l o bp → |a-(j+bp)| < 2*ρ) := by
  have g1 : a + cont n b r (o.2-1) ≤ _ := gVal_ge hn (shift_first h.left h.labA)
  have g3 : j+bp + cont n b r (o.2+1) ≤ _ := gVal_ge hn (shift_third h.right h.labJ)
  obtain ⟨f1,f2⟩ := hF
  rw [abs_le] at f1 f2
  rw [abs_lt]
  simp only [gainA,gainB,czVal,cz1Val,h.u,h.w]
  rcases lt_or_gt_of_ne h.ne with e | e
  · have g2 : j+bp + cont n b r (o.2+1) ≤ _ := gVal_ge hn (shift_second h.left h.right e h.labJ)
    rw [ite_eq_right (not_lt.mpr e.le),ite_eq_right (not_lt.mpr e.le),min_eq_left e.le]
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rintro (h0 | h0) <;> constructor <;> linarith
  · have g4 : a + cont n b r (o.2-1) ≤ _ := gVal_ge hn (shift_fourth h.left h.right e h.labA)
    rw [ite_eq_left e,ite_eq_left e,min_eq_right e.le]
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rintro (h0 | h0) <;> constructor <;> linarith

lemma gain_of_pos (h : 0 < priceInt n b r hor l o bp) :
    0 < gainA n b r hor l o bp ∨ 0 < gainB n b r hor l o bp := by
  by_contra hc
  rw [not_or,not_lt,not_lt] at hc
  rw [price_gains,max_eq_right hc.1,max_eq_right hc.2] at h
  linarith

/-- E:tt-price-cap: the weight of the prices. -/
lemma price_le (hn : good n) (hρ : 0 ≤ ρ) (hF : Flat n b r o.2 ρ) :
    ∫ bp in priceSet n b r hor l o, priceInt n b r hor l o bp ≤ 16*ρ^2 := by
  rcases (priceSet n b r hor l o).eq_empty_or_nonempty with he | ⟨b₀,hb₀⟩
  · rw [he,Measure.restrict_empty,integral_zero_measure]; positivity
  obtain ⟨a,j,h₀⟩ := price_read hb₀
  let I := Icc (a-j-2*ρ) (a-j+2*ρ)
  have hi : Integrable (I.indicator fun _ : ℝ => 4*ρ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h0 : ∀ x, 0 ≤ I.indicator (fun _ : ℝ => 4*ρ) x := fun x =>
    indicator_nonneg (fun _ _ => by positivity) x
  have hle (x : ℝ) (hx : x ∈ priceSet n b r hor l o) :
      priceInt n b r hor l o x ≤ I.indicator (fun _ => 4*ρ) x := by
    obtain ⟨a',j',h⟩ := price_read hx
    have ea : a' = a := WithBot.coe_injective (h.first.symm.trans h₀.first)
    have ej : j' = j := WithBot.coe_injective (h.second.symm.trans h₀.second)
    subst ea ej
    obtain ⟨⟨h1,h2⟩,h3⟩ := gains_le hn h hF
    rcases (priceInt_nonneg (n := n) (b := b) (r := r) (hor := hor) (l := l) (o := o)
      (bp := x)).eq_or_lt with e | e
    · rw [← e]; exact h0 x
    · have h4 := abs_lt.mp (h3 (gain_of_pos e))
      rw [indicator_of_mem (show x ∈ I from ⟨by linarith,by linarith⟩),price_gains]
      linarith [max_le h1 (by linarith : (0:ℝ) ≤ 2*ρ),max_le h2 (by linarith : (0:ℝ) ≤ 2*ρ)]
  calc _ ≤ ∫ x in priceSet n b r hor l o, I.indicator (fun _ => 4*ρ) x := by
        by_cases hm : IntegrableOn (priceInt n b r hor l o) (priceSet n b r hor l o)
        · refine integral_mono_ae hm hi.integrableOn ?_
          have hS : NullMeasurableSet (priceSet n b r hor l o) :=
            (price_section_meas (l := l) (b := b) (o := o) (hor := hor) hn (r:ℝ) hor rfl
              hor.2).1.nullMeasurableSet.congr (by rw [Real.toNNReal_coe])
          exact (ae_restrict_iff'₀ hS).mpr (.of_forall hle)
        · rw [integral_undef hm]; exact integral_nonneg h0
    _ ≤ ∫ x, I.indicator (fun _ => 4*ρ) x :=
        setIntegral_le_integral hi (.of_forall h0)
    _ = 16*ρ^2 := by
        rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul]
        ring

/-- A launch and the displacement of the labels keep every score at most one site away. -/
lemma launch_keeps {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (z x : ℤ) :
    ∃ y, (y = x ∨ y = x-1) ∧ F x ≤ shiftArr (launchArr z F) (launchLab z F lab) y := by
  have h : F x ≤ launchArr z F x := by
    unfold launchArr
    split_ifs with h1 h2
    · subst h1
      cases F x with
      | bot => exact bot_le
      | coe q => exact_mod_cast (by linarith : q ≤ q+1)
    · exact le_max_left _ _
    · exact le_rfl
  by_cases hl : launchLab z F lab x = some true
  · refine ⟨x-1,.inr rfl,h.trans ?_⟩
    unfold shiftArr
    rw [sub_add_cancel,ite_eq_left hl]
    exact le_max_right _ _
  · refine ⟨x,.inl rfl,h.trans ?_⟩
    unfold shiftArr
    rw [ite_eq_right hl]
    exact le_max_left _ _

/-- The bound for the continuation at every site that a winner can use. -/
def Gradient (n : Counts) (b : Cell.Bits) (r : Time) (K R : ℝ) : Prop :=
  ∀ x : ℤ, |(x:ℝ)| ≤ K → cont n b r x ≤ cont n b r (x-1) + R

/-- The competing maximum keeps every score up to R. -/
lemma score_le_g (hn : good n) {K v : ℝ} (hR : 0 ≤ R) (hG : Gradient n b r K R) {x : ℤ}
    (hx : |(x:ℝ)| ≤ K) (hv : (v:WithBot ℝ) ≤ fArr n b r hor l bp x) (z : ℤ) :
    v + cont n b r x - R ≤ gVal n b r hor l bp z := by
  obtain ⟨y,hy,h⟩ := launch_keeps (F := fArr n b r hor l bp) (lab := labAt n b r hor l bp) z x
  have h1 : v + cont n b r y ≤ _ := gVal_ge hn (hv.trans h)
  rcases hy with rfl | rfl
  · linarith
  · linarith [hG x hx]

/-- The maximum of a list splits at every cut, at a site within the reach. -/
lemma best_site (hn : good n) (hr : r < hor) {l' : Ordered.Offers}
    (hs : ∀ k, l'.site k = l.j ∨ ∃ k', l.site k' = l'.site k) :
    ∃ x : ℤ, ∃ v : ℝ, |(x:ℝ)| ≤ reachVal n b hor hor l ∧ (v:WithBot ℝ) ≤ dA n b r hor l' x ∧
      mABot n b hor l' = ((mAVal n b hor l':ℝ):WithBot ℝ) ∧
      mAVal n b hor l' ≤ v + cont n b r x := by
  obtain ⟨p₀,h1,h2⟩ := continues hn b (bot_le : (0:Time) ≤ hor) (l'.site ⟨0,l'.nonempty⟩)
  have hne : mABot n b hor l' ≠ ⊥ := fun e => by
    have h3 := le_mABot (l := l') hn (whole_iff.mpr h1) h2.symm
    rw [e] at h3
    exact absurd (le_bot_iff.mp h3) WithBot.coe_ne_bot
  obtain ⟨k,p,hp,hk,hm⟩ := mABot_attained hn hne
  have hv : mAVal n b hor l' = l'.offer k + p.reward := by rw [mAVal,hm]; rfl
  have hr' : (r:ℝ) < hor := hr
  have o1 : before (-(hor:ℝ)) ≤ before (-(r:ℝ)) := layer_mono (by linarith)
  have o2 : before (-(r:ℝ)) ≤ before (-((0:Time):ℝ)) :=
    layer_mono (by rw [NNReal.coe_zero]; linarith [r.coe_nonneg])
  obtain ⟨p1,p2,r1⟩ := split_at (whole_iff.mp hp) (.inl rfl) o1 o2
  rw [← hk] at p1
  have d1 := le_dA hn hr.le p1
  have d2 := (reward_le_pval (s := 0) hn bot_le p2).trans (pval_le_sMax hn _ _)
  refine ⟨p.site (before (-(r:ℝ))),_,site_reach hn hp ?_ hr,d1,by rw [hv]; exact hm,?_⟩
  · rw [← hk]; exact hs k
  · have d3 : (((p.restrict (before (-(r:ℝ))) (before (-((0:Time):ℝ)))).reward:ℝ):WithBot ℝ) ≤
        ((cont n b r (p.site (before (-(r:ℝ)))):ℝ):WithBot ℝ) := by
      rw [← cont_coe hn]; exact d2
    have d4 := WithBot.coe_le_coe.mp d3
    rw [hv,r1,Int.cast_add]
    linarith

/-- Both maxima survive in every competing maximum up to R. -/
lemma maxima_le_g (hn : good n) (hr : r < hor) (hR : 0 ≤ R)
    (hG : Gradient n b r (reachVal n b hor hor l) R) (z : ℤ) :
    max (mAVal n b hor l) (mJVal n b hor l + bp) - R ≤ gVal n b r hor l bp z := by
  obtain ⟨x,v,h1,h2,-,h4⟩ := best_site (n := n) (b := b) (l := l) (l' := l) hn hr
    fun k => .inr ⟨k,rfl⟩
  obtain ⟨y,w,k1,k2,-,k4⟩ := best_site (n := n) (b := b) (l := l) (l' := single l) hn hr
    fun k => .inl rfl
  have h5 := score_le_g (bp := bp) (hor := hor) (l := l) hn hR hG h1
    (h2.trans (le_max_left _ _)) z
  rw [single_dA] at k2
  rw [single_mAVal] at k4
  have k5 := score_le_g (v := w+bp) (bp := bp) (hor := hor) (l := l) hn hR hG k1
    (by rw [WithBot.coe_add]; exact (add_le_add_left k2 _).trans (le_max_right _ _)) z
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

/-- A contributing price: both best values are close to the maxima. -/
lemma price_slack (hn : good n) (hr : r < hor) (hR : 0 ≤ R)
    (hG : Gradient n b r (reachVal n b hor hor l) R) (hF : Flat n b r o.2 ρ) {a j : ℝ}
    (h : Read n b r hor l o bp a j) (hp : 0 < priceInt n b r hor l o bp) :
    max (mAVal n b hor l) (mJVal n b hor l + bp) < a + cont n b r o.2 + R + 2*ρ ∧
      max (mAVal n b hor l) (mJVal n b hor l + bp) < j + bp + cont n b r (o.2+1) + R + 2*ρ := by
  have g1 := maxima_le_g (bp := bp) hn hr hR hG o.2
  have g2 := maxima_le_g (bp := bp) hn hr hR hG (o.2+1)
  obtain ⟨f1,f2⟩ := hF
  rw [abs_le] at f1 f2
  have m1 := min_le_left (uVal n b r hor l o bp) (wVal n b r hor l o bp)
  have m2 := min_le_right (uVal n b r hor l o bp) (wVal n b r hor l o bp)
  rw [h.u,h.w] at m1 m2
  obtain ⟨c1,c2⟩ := missing_near (n := n) (b := b) (r := r) (hor := hor) (l := l) (o := o) (bp := bp)
  rcases gain_of_pos hp with e | e
  · unfold gainA at e
    rw [h.u,h.w] at e
    rcases c1 with c | c <;> rw [c] at e <;> constructor <;> linarith
  · unfold gainB at e
    rw [h.u,h.w] at e
    rcases c2 with c | c <;> rw [c] at e <;> constructor <;> linarith

/-- Truncation does not change a price integrand on the set of prices. -/
lemma capped_eq (hn : good n) (hr : r < hor) (hR : 0 ≤ R)
    (hG : Gradient n b r (reachVal n b hor hor l) R) (hF : Flat n b r o.2 ρ)
    (hL : R + 2*ρ ≤ L) (hb : bp ∈ priceSet n b r hor l o) :
    cappedInt n b r hor l o L bp = priceInt n b r hor l o bp := by
  obtain ⟨a,j,h⟩ := price_read hb
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hF.1
  rcases (priceInt_nonneg (n := n) (b := b) (r := r) (hor := hor) (l := l) (o := o)
    (bp := bp)).eq_or_lt with e | e
  · refine le_antisymm cappedInt_le ?_
    rw [← e]
    unfold cappedInt
    split_ifs
    · exact add_nonneg (le_min (by linarith) (le_max_right _ _))
        (le_min (by linarith) (le_max_right _ _))
    · exact le_rfl
  obtain ⟨s1,s2⟩ := price_slack hn hr hR hG hF h e
  obtain ⟨⟨h1,h2⟩,-⟩ := gains_le hn h hF
  -- both best values are at most the maxima
  have hle : (r:ℝ) ≤ hor := hr.le
  have t1 : a + cont n b r o.2 ≤ mAVal n b hor l := by
    obtain ⟨k,p,p1,p2⟩ := dA_attained hn hr.le (l := l) (y := o.2) (b := b) (by
      rw [h.first]; exact WithBot.coe_ne_bot)
    obtain ⟨q,x,q1,q2⟩ := exit_attained hn b r o.2
    obtain ⟨w1,w2,-⟩ := join_at p1 q1
    obtain ⟨-,-,-,-,m1,-⟩ := best_site (n := n) (b := b) (l := l) (l' := l) hn hr
      fun k => .inr ⟨k,rfl⟩
    have m2 := le_mABot (l := l) hn (whole_iff.mpr w1.1) w1.2.1.symm
    rw [m1] at m2
    have m3 := WithBot.coe_le_coe.mp m2
    have m4 : a = l.offer k + p.reward := WithBot.coe_injective (h.first.symm.trans p2)
    have m5 : cont n b r o.2 = q.reward :=
      WithBot.coe_injective ((cont_coe hn o.2).symm.trans q2)
    rw [m4,m5]
    rw [w2] at m3
    push_cast at m3
    linarith
  have t2 : j + cont n b r (o.2+1) ≤ mJVal n b hor l := by
    obtain ⟨k,p,p1,p2⟩ := dA_attained hn hr.le (l := single l) (y := o.2+1) (b := b) (by
      rw [single_dA,h.second]; exact WithBot.coe_ne_bot)
    obtain ⟨q,x,q1,q2⟩ := exit_attained hn b r (o.2+1)
    obtain ⟨w1,w2,-⟩ := join_at p1 q1
    obtain ⟨-,-,-,-,m1,-⟩ := best_site (n := n) (b := b) (l := l) (l' := single l) hn hr
      fun k => .inl rfl
    have m2 := le_mABot (l := single l) hn (whole_iff.mpr w1.1) w1.2.1.symm
    rw [m1,single_mAVal] at m2
    have m3 := WithBot.coe_le_coe.mp m2
    have m4 : j = (single l).offer k + p.reward :=
      WithBot.coe_injective (h.second.symm.trans (single_dA.symm.trans p2))
    have m5 : cont n b r (o.2+1) = q.reward :=
      WithBot.coe_injective ((cont_coe hn (o.2+1)).symm.trans q2)
    rw [m4,m5]
    rw [w2] at m3
    push_cast at m3
    linarith
  have hd : |bp - deltaVal n b hor l| ≤ L := by
    have n1 := le_max_left (mAVal n b hor l) (mJVal n b hor l + bp)
    have n2 := le_max_right (mAVal n b hor l) (mJVal n b hor l + bp)
    unfold deltaVal
    rw [abs_le]
    constructor <;> linarith
  have g (z : ℤ) : max (gVal n b r hor l bp z)
      (max (mAVal n b hor l) (mJVal n b hor l + bp) - L) = gVal n b r hor l bp z :=
    max_eq_left (le_trans (by linarith) (maxima_le_g (bp := bp) hn hr hR hG z))
  rw [cappedInt,ite_eq_left hd]
  simp only [g]
  exact congrArg₂ (· + ·) (min_eq_right (max_le (h1.trans (by linarith)) (by linarith)))
    (min_eq_right (max_le (h2.trans (by linarith)) (by linarith)))

end TetrominoDeposition.Exchange.Weights
