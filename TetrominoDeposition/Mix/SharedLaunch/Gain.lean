/-
Le Chen. L:mix-a61: k panels of one age, each with the gain of L:mix-a46
back to the site next to y, give a segment of score k A_s. The gain on one copy of the clocks
becomes an event of one panel of the film, and the panels are independent. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SharedLaunch.Bounds
public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Mix.Interior.Shift
import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Shells.PassageAgreement.Closure
import TetrominoDeposition.Shells.HistoryJoin.Slide
import TetrominoDeposition.Mix.Interior.Bridge
import TetrominoDeposition.Mix.Interior.Pieces
import TetrominoDeposition.Mix.Interior.Slide
import TetrominoDeposition.Mix.Shell.Positive
import TetrominoDeposition.Ring.DyadicBox.Closure
import TetrominoDeposition.Shells.Interior.CylRead
import TetrominoDeposition.Shells.Interior.PackJoin
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Shells.Diameter.SpliceStay
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.SharedLaunch

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Common Shells.PanelShift
open Shells.Variables (Scales)
open Shells.Diameter (Gain panel)
open FreeScores (flat speed₀)

universe v

section Panels

variable {S : Scales} {v a t z A H D r : ℝ} {Y Z : AxisZ}

/-- The gain in a panel moves with the launches. -/
lemma gain_move (h : Interior.Follows a t r Y Z) (hY : Gain S v a t z A H D Y) :
    Gain S v (a+r) t z A H D Z := by
  intro i hi y hy
  obtain ⟨p,hp,hs,hf,hc,hv⟩ := hY i hi y hy
  have hq := Shell.carry_endpoints (Z := Z) (r := r) (a := Shells.before a)
    (c := Shells.before (a+t)) (fun u w h1 h2 => h u
    ⟨Shells.HistoryJoin.time_mono h1,Shells.HistoryJoin.time_mono h2⟩ w) ⟨hp,hs,hf⟩
  rw [slide_before,slide_before,show a+t+r = a+r+t by ring] at hq
  refine ⟨carry r p,hq.1,hq.2.1,hq.2.2,fun c hc' => ?_,?_⟩
  · rw [Interior.carry_at]
    exact hc _ (Interior.carry_on hc')
  · rwa [Interior.carry_cost]

lemma gain_iff (h : Interior.Follows a t r Y Z) :
    Gain S v a t z A H D Y ↔ Gain S v (a+r) t z A H D Z := by
  refine ⟨gain_move h,fun hZ => ?_⟩
  have := gain_move h.back hZ
  rwa [add_neg_cancel_right] at this

lemma gain_reads (S : Scales) (v a t z A H D : ℝ) :
    ∃ E, Reads (Gain S v a t z A H D) E := by
  change Diameter.Visible id _
  have h (i y : ℤ) : Diameter.Visible id (fun X => ∃ p,
      Shells.Interior.InBand (Shells.before a) (Shells.before (a+t))
        (siteWindow z (D*S.W t)) X p ∧
      (p.start = i ∧ p.finish = y ∧ v*t - p.reward ≤ -(H*S.B t))) := by
    refine Shells.Interior.cyl_visible measurable_id fun p hp =>
      (Diameter.Visible.of_meas (measurableSet_eq_fun hp.start measurable_const)).and
        ((Diameter.Visible.of_meas (measurableSet_eq_fun hp.finish measurable_const)).and ?_)
    exact Diameter.Visible.of_meas
      (measurableSet_le (measurable_const.sub hp.reward) measurable_const)
  have h' := Diameter.Visible.all fun i : ℤ => Diameter.Visible.all fun y : ℤ =>
    (Diameter.Visible.const (Y := id) (i ∈ siteWindow z (A*S.W t))).imp
      ((Diameter.Visible.const (Y := id) (y ∈ siteWindow z (A*S.W t))).imp (h i y))
  refine h'.congr fun X _ => ?_
  have cost {p : History} (hp : panel a t X p) : p.cost v = v*t - p.reward := by
    have e : p.duration = t := by
      rw [History.duration,hp.2.1,hp.2.2]
      exact add_sub_cancel_left a t
    rw [History.cost,e]
  constructor
  · intro g i hi y hy
    obtain ⟨p,⟨hp,hc⟩,hs,hf,hv⟩ := g i y hi hy
    exact ⟨p,hp,hs,hf,hc,by rwa [cost hp]⟩
  · intro g i y hi hy
    obtain ⟨p,hp,hs,hf,hc,hv⟩ := g i hi y hy
    exact ⟨p,⟨hp,hc⟩,hs,hf,by rwa [← cost hp]⟩

private lemma gain_turns {i : ℤ} {k : ℕ} {u s d : ℝ} (h : Cutting Y) (hw : 0 < S.W s)
    (hk : 1 ≤ k) (hg : ∀ j < k, Gain S v (u+(j:ℕ)*s) s i 1 H d Y) :
    ∃ p, panel u (k*s) Y p ∧ p.start = i ∧ p.finish = i ∧
      p.Confined none (siteWindow i (d*S.W s)) ∧ p.cost v ≤ -(k*(H*S.B s)) := by
  have hi : i ∈ siteWindow (i:ℝ) (1*S.W s) := by
    change |(i:ℝ)-i| ≤ _
    simpa using hw.le
  induction k, hk using Nat.le_induction with
  | base =>
    simpa using hg 0 (by decide) i hi i hi
  | succ k _ ih =>
    obtain ⟨p,hp,hs,hf,hp',hv⟩ := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    obtain ⟨q,hq,hs',hf',hq',hv'⟩ := hg k (Nat.lt_succ_self _) i hi i hi
    have he := hf.trans hs'.symm
    obtain ⟨hr,hr'⟩ := Diameter.splice_two h hp hq he
    refine ⟨p.join q,?_,hs,hr'.trans hf',Shells.Interior.cyl_join h hp hq he hp' hq',?_⟩
    · unfold panel
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hr
    · rw [Shells.Interior.Pack.join_cost (hp.2.2.trans hq.2.1.symm),Nat.cast_succ]
      linarith only [hv,hv']

/-- The returns in k panels give one segment. -/
lemma gain_segment {k : ℕ} {u s d y W : ℝ} (h : Cutting Y) (hw : 1 ≤ S.W s) (hk : 1 ≤ k)
    (hd : d+1 ≤ W) (hg : ∀ j < k, Gain S v (u+(j:ℕ)*s) s ⌊y⌋ 1 H d Y) :
    Reaches v u (k*s) (W*S.W s) (k*(H*S.B s)) y Y := by
  obtain ⟨p,hp,_,_,hc,hv⟩ := gain_turns h (zero_lt_one.trans_le hw) hk hg
  refine ⟨p,hp.1,hp.2.1.ge,hp.2.2.trans_le (Diameter.splice_before_lt_after _).le,?_,?_⟩
  · intro c hl
    have hi := abs_le.mp (show |(p.site c:ℝ) - ⌊y⌋| ≤ d*S.W s from hc c hl)
    change |(p.site c:ℝ) - y| ≤ _
    apply abs_le.mpr
    have hW := mul_le_mul_of_nonneg_right hd (zero_le_one.trans hw)
    constructor <;> linarith only [hi.1,hi.2,hW,hw,Int.floor_le y,Int.lt_floor_add_one y]
  · rw [History.cost] at hv
    rw [History.centered]
    linarith only [hv]

end Panels

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- A path on one copy of the clocks is a path on the film with the same visited sites. -/
lemma film_trail {w : S × S} {s t : Graphical.Time} (hn : Graphical.good (X.N w.2))
    (hst : s ≤ t) {x y q : ℤ} {V : Set ℤ}
    (h : Ring.Confined.traceLine (X.N w.2) (X.B w.2) s (Ioc s t) x y q V) :
    ∃ p : History, p.Across (film X w) none (Shells.before (-(t:ℝ))) (Shells.before (-(s:ℝ))) ∧
      p.start = x ∧ p.finish = y ∧ p.reward = q ∧ ∀ c, p.site c ∈ V := by
  obtain ⟨cs,h,rfl⟩ := h
  have h' : (cs,y,q) ∈ Graphical.routes (X.N w.2) (Cell.marks (X.B w.2)) s t x := h
  rw [← (passageAgreement (X.N w.2) hn (X.B w.2) (Cell.stored X.N X.B w.1) s t hst x).1] at h'
  obtain ⟨p,hp,hx,he⟩ := h'
  simp only [Prod.mk.injEq] at he
  refine ⟨p,hp,hx,he.2.1.symm,he.2.2.symm,fun c => ?_⟩
  have := Interior.site_trail p c
  unfold Interior.trail at this
  rwa [hx,← he.1] at this

/-- The gain in one panel of the film, with common constants. -/
theorem uniform_panel (h : UniformBoxGain.{v}) : ∃ D p t₁ : ℝ, 0 < p ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ (a : ℝ) (y : ℤ), ∃ E,
        Reads (Gain (flat A) (speed₀ X) a (t / X.α) y 1 X.d⁻¹ D) E ∧
        (Diameter.Region.mk a (a + t / X.α) univ).Local (fun Y => Y ∈ E) ∧
        p ≤ (filmLaw X).real E := by
  obtain ⟨D,p,t₁,-,hp,ht₁,h⟩ := h 1 1 zero_lt_one zero_lt_one
  refine ⟨D,p,t₁,hp,ht₁,fun S _ X t A ht hA a y => ?_⟩
  have := X.prob
  have ht₀ : 0 < t := zero_lt_one.trans_le (ht₁.trans ht)
  have ht' : 0 < t / X.α := div_pos ht₀ X.pos
  have hpres := FreeScores.film_preserving X
  obtain ⟨E,hE⟩ := gain_reads (flat A) (speed₀ X) a (t / X.α) y 1 X.d⁻¹ D
  refine ⟨E,hE,fun Y Y' hY hY' hh => propext ?_,?_⟩
  · refine (hE.2 _ hY).trans (Iff.trans ?_ (hE.2 _ hY').symm)
    have hf : Interior.Follows a (t / X.α) 0 Y Y' := fun s hs w => by
      rw [add_zero]
      exact hh s hs w trivial
    have := gain_iff (S := flat A) (v := speed₀ X) (z := y) (A := 1) (H := X.d⁻¹) (D := D) hf
    rwa [add_zero] at this
  obtain ⟨-,hb⟩ := h S X t A ht hA 0 y le_rfl
  refine hb.trans ?_
  obtain ⟨F⟩ := Interior.film_data X
  have e1 : (filmLaw X).real E = (X.law.prod X.law).real
      {ω | Gain (flat A) (speed₀ X) a (t / X.α) y 1 X.d⁻¹ D (film X ω)} := by
    rw [filmLaw,map_measureReal_apply hpres.measurable hE.1]
    refine measureReal_congr ?_
    filter_upwards [FreeScores.film_regular X] with ω hω using hE.2 _ hω.1
  rw [e1,Interior.event_shift F
    (fun b Y => Gain (flat A) (speed₀ X) b (t / X.α) y 1 X.d⁻¹ D Y)
    (fun _ _ _ _ hf => gain_iff hf) a (gain_reads ..)]
  set G := gainIn X 0 (0 + t) (sitesNear y (1 * A ^ 2)) (sitesNear y (D * A ^ 2)) (-(1 * A))
  have hsnd : (X.law.prod X.law).real (univ ×ˢ G) = X.law.real G := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  refine hsnd.symm.le.trans ?_
  have hg : ∀ᵐ ω ∂X.law.prod X.law, Graphical.good (X.N ω.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hg] with ω hg hm
  have hm : ω.2 ∈ G := hm.2
  have h0 : X.physical 0 = 0 := Interior.physical_zero X
  have ht2 : ((X.physical (0+t) : NNReal) : ℝ) = t / X.α := by
    rw [zero_add]
    exact Interior.physical_real X ht₀.le
  intro i hi j hj
  obtain ⟨q,V,hq,hV,hc⟩ := hm (Ioc (X.physical 0) (X.physical (0+t)))
    ⟨Ioo_subset_Ioc_self,Ioc_subset_Icc_self⟩ i hi j hj
  obtain ⟨b,hb,hs,hf,hr,hv⟩ := film_trail hg (h0 ▸ zero_le)
    ((Interior.piece_line (w := ω) hg).1 hq)
  rw [ht2,h0,NNReal.coe_zero,neg_zero] at hb
  have hb' : panel (-(t / X.α)) (t / X.α) (film X ω) b := by
    unfold panel
    rwa [neg_add_cancel]
  refine ⟨b,hb',hs,hf,fun c _ => hV (hv c),?_⟩
  have hd : b.duration = t / X.α := by
    rw [History.duration,hb'.2.1,hb'.2.2]
    exact add_sub_cancel_left _ _
  have e := Interior.cost_scaled (X := X) (t := t) q
  have hc' : pathCost X t q ≤ -A := by simpa using hc
  rw [History.cost,hd,hr]
  have e2 : speed₀ X * (t / X.α) - q = X.d⁻¹ * pathCost X t q := by
    rw [← e]
    exact (inv_mul_cancel_left₀ X.d_pos.ne' _).symm
  rw [e2]
  change _ ≤ -(X.d⁻¹ * A)
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left hc' (inv_nonneg.2 X.d_pos.le)

/-- A segment of score k A_s in k panels has probability at least exp(-C k). -/
theorem uniform_reach (h : UniformBoxGain.{v}) : ∃ C t₁ : ℝ, 0 < C ∧ 1 ≤ t₁ ∧
    ∀ d : ℝ, 2 ≤ d → ∀ᶠ k : ℕ in atTop,
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s B : ℝ), t₁ ≤ s → IsScale X s B →
        ∀ u y : ℝ, ∀ E, Reads (Reaches (speed₀ X) u (k*(s / X.α)) (d*k*B^2)
          (k*(X.d⁻¹*B)) y) E → Real.exp (-C*k) ≤ (filmLaw X).real E := by
  obtain ⟨D,p,t₁,hp,ht₁,h⟩ := uniform_panel h
  let C := |Real.log p| + 1
  have ha : Real.exp (-C) ≤ p := by
    rw [← Real.le_log_iff_exp_le hp]
    unfold C
    linarith only [neg_le_abs (Real.log p)]
  refine ⟨C,t₁,by unfold C; positivity,ht₁,?_⟩
  intro d hd
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (D+1))] with k hk hk'
  intro S _ X s B hs hB u y E hE
  have := film_prob X
  have hs' : 0 < s / X.α := div_pos (zero_lt_one.trans_le (ht₁.trans hs)) X.pos
  have hpres := FreeScores.film_preserving X
  choose F hF using fun j : Fin k => h S X s B hs hB (u+(j:ℕ)*(s / X.α)) ⌊y⌋
  have hm (j) := (hF j).1.1
  have hh : p^k ≤ (filmLaw X).real (⋂ j, F j) :=
    panel_product (u := u) (film_clocks X) hs' hp hm (fun j => (hF j).2.1)
      (fun j => (hF j).2.2)
  rw [mul_comm (-C),Real.exp_natCast_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le ha k).trans (hh.trans ?_)
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← hpres.measure_preimage (MeasurableSet.iInter hm).nullMeasurableSet,
    ← hpres.measure_preimage hE.1.nullMeasurableSet]
  refine measure_mono_ae ?_
  filter_upwards [FreeScores.film_regular X] with ω hω hX
  refine (hE.2 _ hω.1).2 (gain_segment (S := flat B) (H := X.d⁻¹) (film_cut hω.1)
    (one_le_pow₀ hB.1) hk (hk'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_two.trans hd))) ?_)
  intro j hj
  exact ((hF ⟨j,hj⟩).1.2 _ hω.1).1 (mem_iInter.1 hX _)

end TetrominoDeposition.Mix.SharedLaunch
