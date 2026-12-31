/-
Le Chen. The best score between two layers as a supremum over the countably
many scripts, and the prices of the failure test. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsPricesTarget
public import TetrominoDeposition.Exchange.OptionsFailPrices
public import TetrominoDeposition.Shells.Diameter.Read
import TetrominoDeposition.Shells.Count.ReadWindow
import TetrominoDeposition.Exchange.OptionsEnter
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid
  read_start read_finish read_reward)

namespace PriceRead

variable {a c : Layer} {I T : ℤ → WithBot ℝ} {X Y : AxisZ}

/-- The scores of the paths from a to c. -/
def scores (a c : Layer) (I T : ℤ → WithBot ℝ) (X : AxisZ) : Set ℝ :=
  {s | ∃ p, Scores (fun p => p.Across X none a c) (Faces I T) p s}

def readable (a c : Layer) (I T : ℤ → WithBot ℝ) (i : Script) : Set AxisZ :=
  {X | X ∈ readSet a c i ∧ I (readHistory a c i X).start ≠ ⊥ ∧
    T (readHistory a c i X).finish ≠ ⊥}

def value (a c : Layer) (I T : ℤ → WithBot ℝ) (i : Script) (X : AxisZ) : ℝ :=
  (I (readHistory a c i X).start).unbotD 0 + (T (readHistory a c i X).finish).unbotD 0 +
    ((readHistory a c i X).reward : ℝ)

open scoped Classical in
/-- The best score, with ⊥ for no path and ⊤ for unbounded scores. -/
def top (a c : Layer) (I T : ℤ → WithBot ℝ) (X : AxisZ) : EReal :=
  ⨆ i : Script, if X ∈ readable a c I T i then ((value a c I T i X : ℝ) : EReal) else ⊥

open scoped Classical in
/-- Only finite values are prices. -/
def finite (x : EReal) : WithBot ℝ := if x = ⊤ ∨ x = ⊥ then ⊥ else ((x.toReal : ℝ) : WithBot ℝ)

lemma readable_meas (i : Script) : MeasurableSet (readable a c I T i) :=
  (readSet_meas a c i).inter
    (((read_start a c i) (Set.to_countable {k | I k ≠ ⊥}).measurableSet).inter
      ((read_finish a c i) (Set.to_countable {k | T k ≠ ⊥}).measurableSet))

lemma value_meas (i : Script) : Measurable (value a c I T i) :=
  (((measurable_of_countable fun k : ℤ => (I k).unbotD 0).comp (read_start a c i)).add
    ((measurable_of_countable fun k : ℤ => (T k).unbotD 0).comp (read_finish a c i))).add
    ((measurable_of_countable fun k : ℤ => (k:ℝ)).comp (read_reward a c i))

lemma top_meas : Measurable (top a c I T) := by
  classical
  exact Measurable.iSup fun i => Measurable.ite (readable_meas i)
    (measurable_coe_real_ereal.comp (value_meas i)) measurable_const

lemma readable_scores (hX : RegularAxis X) {i : Script} (h : X ∈ readable a c I T i) :
    value a c I T i X ∈ scores a c I T X := by
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp h.2.1
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp h.2.2
  refine ⟨_,readHistory_valid hX h.1,u+w,⟨u,w,hu.symm,hw.symm,rfl⟩,?_⟩
  simp only [value,← hu,← hw,WithBot.unbotD_coe]

lemma scores_readable (hX : RegularAxis X) {s : ℝ} (h : s ∈ scores a c I T X) :
    ∃ i, X ∈ readable a c I T i ∧ value a c I T i X = s := by
  obtain ⟨p,hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
  refine ⟨i,⟨hi,by rw [hu]; exact WithBot.coe_ne_bot,by rw [hw]; exact WithBot.coe_ne_bot⟩,?_⟩
  simp only [value,hu,hw,WithBot.unbotD_coe]

lemma top_eq (hX : RegularAxis X) :
    top a c I T X = sSup ((fun s : ℝ => (s : EReal)) '' scores a c I T X) := by
  classical
  refine le_antisymm (iSup_le fun i => ?_) (sSup_le ?_)
  · split_ifs with h
    · exact le_sSup ⟨_,readable_scores hX h,rfl⟩
    · exact bot_le
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨i,hi,rfl⟩ := scores_readable hX hs
    refine le_iSup_of_le i ?_
    rw [ite_eq_left hi]

/-- Finitely many starts with a price give finitely many scores. -/
lemma scores_finite (hf : FiniteSearch X) (hI : {k | I k ≠ ⊥}.Finite) :
    (scores a c I T X).Finite := by
  have h : (⋃ k ∈ {k | I k ≠ ⊥}, {p : History | p.Across X none a c ∧ p.start = k}).Finite :=
    hI.biUnion fun k _ => hf none a c k
  refine (h.image fun p : History =>
    (I p.start).unbotD 0 + (T p.finish).unbotD 0 + (p.reward : ℝ)).subset ?_
  rintro _ ⟨p,hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
  refine ⟨p,mem_iUnion₂.mpr ⟨p.start,?_,hp,rfl⟩,?_⟩
  · change I p.start ≠ ⊥
    rw [hu]; exact WithBot.coe_ne_bot
  · simp only [hu,hw,WithBot.unbotD_coe]

lemma top_maximum (hX : RegularAxis X) (hf : FiniteSearch X) (hI : {k | I k ≠ ⊥}.Finite) :
    Maximum (fun p => p.Across X none a c) (Faces I T) (finite (top a c I T X)) := by
  change Shells.Best (scores a c I T X) _
  rw [top_eq hX]
  rcases (scores a c I T X).eq_empty_or_nonempty with h | h
  · exact .inl ⟨h,by simp [h,finite]⟩
  · obtain ⟨r,hr,hm⟩ := (scores_finite (T := T) (a := a) (c := c) hf hI).exists_maximalFor id _ h
    have hg : IsGreatest (scores a c I T X) r := ⟨hr,fun s hs => by
      by_contra! hh
      exact absurd (hm hs hh.le) (not_le.mpr hh)⟩
    refine .inr ⟨r,hg,?_⟩
    have e : sSup ((fun s : ℝ => (s : EReal)) '' scores a c I T X) = (r : EReal) := by
      refine IsLUB.sSup_eq (IsGreatest.isLUB ⟨⟨r,hr,rfl⟩,?_⟩)
      rintro _ ⟨s,hs,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hg.2 hs)
    rw [e,finite,ite_eq_right (by simp)]
    simp

lemma finite_ne {x : EReal} (h : finite x ≠ ⊥) : ¬ (x = ⊤ ∨ x = ⊥) := fun k => h (ite_eq_left k)

lemma sum_iff (r : ℝ) (x y : EReal) : (r : WithBot ℝ) ≤ finite x + finite y ↔
    (¬ (x = ⊤ ∨ x = ⊥) ∧ ¬ (y = ⊤ ∨ y = ⊥)) ∧ r ≤ x.toReal + y.toReal := by
  by_cases hx : x = ⊤ ∨ x = ⊥
  · simp [finite,hx]
  · by_cases hy : y = ⊤ ∨ y = ⊥
    · simp [finite,hy]
    · simp only [finite,hx,hy,ite_false,not_false_eq_true,and_self,true_and]
      rw [← WithBot.coe_add,WithBot.coe_le_coe]

lemma sum_meas {f g : AxisZ → EReal} (hf : Measurable f) (hg : Measurable g) (r : ℝ) :
    MeasurableSet {X | (r : WithBot ℝ) ≤ finite (f X) + finite (g X)} := by
  simp only [sum_iff]
  have h {f : AxisZ → EReal} (hf : Measurable f) : MeasurableSet {X | ¬ (f X = ⊤ ∨ f X = ⊥)} :=
    ((hf (measurableSet_singleton ⊤)).union (hf (measurableSet_singleton ⊥))).compl
  exact ((h hf).inter (h hg)).inter
    (measurableSet_le measurable_const (hf.ereal_toReal.add hg.ereal_toReal))

/-- A path between two layers reads only the launches between them. -/
lemma scores_congr (h : ∀ t, a ≤ before t → after t ≤ c → ∀ z, Launch X t z ↔ Launch Y t z) :
    scores a c I T X = scores a c I T Y := by
  have e : ∀ p : History, p.Across X none a c ↔ p.Across Y none a c := fun p =>
    ⟨fun hp => Diameter.splice_persist hp fun t h1 h2 e => h t h1 h2 _,
      fun hp => Diameter.splice_persist hp fun t h1 h2 e => (h t h1 h2 _).symm⟩
  ext s
  simp only [scores,Scores,e]

/-- The one site i, with no reward. -/
def only (i : ℤ) : ℤ → WithBot ℝ := fun k => if k = i then ((0:ℝ) : WithBot ℝ) else ⊥

lemma only_iff {i k : ℤ} {s : ℝ} : only i k = ↑s ↔ k = i ∧ free k = ↑s := by
  unfold only free
  split_ifs with h <;> simp [h]

lemma only_finite (i : ℤ) : {k | only i k ≠ ⊥}.Finite :=
  (finite_singleton i).subset fun k hk => by
    by_contra h
    exact hk (ite_eq_right h)

lemma arrive_finite (l : Ordered.Offers) : {k | arrive l k ≠ ⊥}.Finite :=
  (finite_range l.site).subset fun k hk => by
    obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hk
    obtain ⟨j,hj,-⟩ := arrive_some hs.symm
    exact ⟨j,hj⟩

lemma into_scores (l : Ordered.Offers) (X : AxisZ) (lo : ℝ) (i : ℤ) :
    Scores (fun p => p.Across X none (before 0) (before lo)) (Faces (arrive l) (only i)) =
      Scores (Into X lo i) (Faces (arrive l) free) := by
  funext p s
  refine propext ⟨?_,?_⟩
  · rintro ⟨hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    obtain ⟨h1,h2⟩ := only_iff.mp hw
    exact ⟨⟨hp,h1⟩,_,⟨u,w,hu,h2,rfl⟩,rfl⟩
  · rintro ⟨⟨hp,h1⟩,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    exact ⟨hp,_,⟨u,w,hu,only_iff.mpr ⟨h1,hw⟩,rfl⟩,rfl⟩

lemma out_scores (X : AxisZ) (N hi : ℝ) (k : ℤ) :
    Scores (fun p => p.Across X none (after hi) (after N)) (Faces (only k) free) =
      Scores (OutOf X N hi k) (Faces free free) := by
  funext p s
  refine propext ⟨?_,?_⟩
  · rintro ⟨hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    obtain ⟨h1,h2⟩ := only_iff.mp hu
    exact ⟨⟨hp,h1⟩,_,⟨u,w,h2,hw,rfl⟩,rfl⟩
  · rintro ⟨⟨hp,h1⟩,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
    exact ⟨hp,_,⟨u,w,only_iff.mpr ⟨h1,hu⟩,hw,rfl⟩,rfl⟩

end PriceRead

open PriceRead in
theorem priceSupply : PriceSupply := by
  intro l N lo hi h0 h1 h2
  refine ⟨fun X i k => finite (top (before 0) (before lo) (arrive l) (only i) X) +
    finite (top (after hi) (after N) (only k) free X),
    fun r i k => sum_meas top_meas top_meas r,fun X Y hX hY he => ?_,fun X hX hf i k => ?_⟩
  · funext i k
    have e1 : scores (before 0) (before lo) (arrive l) (only i) X =
        scores (before 0) (before lo) (arrive l) (only i) Y := scores_congr fun t _ h z =>
      he t z fun hk => absurd ((Diameter.splice_before_lt_after t).trans_le h)
        (not_lt.mpr (Count.window_start hk.1.1))
    have e2 : scores (after hi) (after N) (only k) free X =
        scores (after hi) (after N) (only k) free Y := scores_congr fun t h _ z =>
      he t z fun hk => absurd (h.trans_lt (Diameter.splice_before_lt_after t))
        (not_lt.mpr (Count.window_stop hk.1.2))
    simp only [top_eq hX,top_eq hY,e1,e2]
  · refine ⟨_,_,?_,?_,rfl⟩
    · have h := top_maximum (T := only i) (a := before 0) (c := before lo) hX hf (arrive_finite l)
      unfold Maximum at h ⊢
      rwa [into_scores] at h
    · have h := top_maximum (T := free) (a := after hi) (c := after N) hX hf (only_finite k)
      unfold Maximum at h ⊢
      rwa [out_scores] at h

/-- What does not read the times of the slab does not read a cylinder in it. -/
lemma OffBox.of_univ {R : Type*} {lo hi : ℝ} {F : Set ℤ} {g : AxisZ → R}
    (hg : OffBox lo hi univ g) : OffBox lo hi F g := fun X Y hX hY he =>
  hg X Y hX hY fun t z hz => he t z fun hk => hz ⟨hk.1,mem_univ _⟩

/-- The failure test with the prices of one list of offers. The tolerance p is chosen
before the list, the cylinder and the horizon. -/
theorem fail_prices {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) (S : Variables.Scales) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    FailTest μ S → ∀ D τ ω l : ℝ, 1 < D → 0 < τ → 0 < ω → 0 < l → l < 12 →
      ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ᶠ r : ℝ in Filter.atTop, ∀ (u : ℝ) (y : ℤ)
        (o : Ordered.Offers) (H : ℝ), 0 ≤ u-6*r → u+6*r ≤ H →
        ∃ (f : AxisZ → ℤ → ℤ → WithBot ℝ) (T : Set AxisZ), MeasurableSet T ∧
          (∀ X, RegularAxis X → FiniteSearch X → ∀ i k, ∃ A Z : WithBot ℝ,
            Maximum (Into X (u-6*r) i) (Faces (arrive o) free) A ∧
            Maximum (OutOf X H (u+6*r) k) (Faces free free) Z ∧ f X i k = A + Z) ∧
          (∀ X, RegularAxis X → PriceFail (u-6*r) (12*r) y (D*S.W r) ((D-1)*S.W r)
            (2*p*S.B r) (ω*S.W r) (l*r) (pairPrice (f X)) X → X ∈ T) ∧
          ∀ g : AxisZ → ℝ≥0∞, Measurable g →
            Blind μ (u-6*r) (u+6*r) (siteWindow y (D*S.W r)) g →
            ∫⁻ X, g X * T.indicator 1 X ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ := by
  intro Q μ hF D τ ω l hD hτ hω hl hl2
  obtain ⟨p,hp,hp1,hev⟩ := hF D τ ω l hD hτ hω hl hl2
  refine ⟨p,hp,hp1,?_⟩
  filter_upwards [hev,Filter.eventually_ge_atTop 0] with r hr hr0 u y o H h0 h1
  obtain ⟨f,hf,hfo,hfm⟩ := priceSupply o H (u-6*r) (u+6*r) h0 (by linarith) h1
  have e : u-6*r+12*r = u+6*r := by ring
  obtain ⟨T,hT,hT1,hT2⟩ := fail_given h (by linarith : 0 ≤ 12*r) f (fun i _ k _ =>
    ⟨fun c => hf c i k,fun X Y hX hY he => congrFun (congrFun
      (hfo.of_univ X Y hX hY (by rwa [e] at he)) i) k⟩) (hr u y)
  rw [e] at hT2
  exact ⟨f,T,hT,hfm,hT1,hT2⟩

end TetrominoDeposition.Exchange
