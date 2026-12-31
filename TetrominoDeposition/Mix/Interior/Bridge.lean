/-
Le Chen. Proof: from the clocks of one record to the film. An event about
the ends and the reward of one path over a window of the film, at any real start, is at most
as likely as the same event for the routes of one record from time zero. The dictionary is the
passage agreement (H01a) and the change of origin is `Shells.axisShift`. Two estimates follow:
the loss of L:mix-a46 and the lower bound for the costs from E:mix-10. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Setting
public import TetrominoDeposition.Mix.RepeatTarget
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Shells.AxisShift.Closure
import TetrominoDeposition.Shells.PanelShift.Closure
import TetrominoDeposition.Shells.Diameter.ExcessDef
import TetrominoDeposition.Shells.Interior.CheapPanel
import TetrominoDeposition.Ring.DyadicBox.Closure
import TetrominoDeposition.Ages.SlabCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Interior

open Graphical (Time Route)
open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter (panel slab)

universe v

/-- Some path over the window [a, a+t) has ends and reward in Φ. -/
def PathEvent (Φ : ℤ → ℤ → ℤ → Prop) (a t : ℝ) (Y : AxisZ) : Prop :=
  ∃ p : History, panel a t Y p ∧ Φ p.start p.finish p.reward

lemma pathEvent_reads (Φ : ℤ → ℤ → ℤ → Prop) (a t : ℝ) : ∃ E, Reads (PathEvent Φ a t) E := by
  have H : Diameter.Visible (id : AxisZ → AxisZ) (fun Y => ∃ p : History,
      p.Across (id Y) none (before a) (before (a+t)) ∧
        ∃ q : ℤ, (p.reward:ℝ) = q ∧ Φ p.start p.finish q) := by
    refine Diameter.Visible.path measurable_id fun p hp => Diameter.Visible.of_meas ?_
    have h : {Y : AxisZ | ∃ q : ℤ, ((p Y).reward:ℝ) = q ∧ Φ (p Y).start (p Y).finish q} =
        ⋃ q : ℤ, {Y | ((p Y).reward:ℝ) = q} ∩
          (fun Y => ((p Y).start, (p Y).finish)) ⁻¹' {z | Φ z.1 z.2 q} := by
      ext Y
      simp
    rw [h]
    exact MeasurableSet.iUnion fun q => (measurableSet_eq_fun hp.reward measurable_const).inter
      ((hp.start.prodMk hp.finish) (Set.to_countable _).measurableSet)
  obtain ⟨E, hE, h⟩ := H
  refine ⟨E, hE, fun Y hY => (h Y hY).trans (exists_congr fun p => and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨q, hq, hΦ⟩
    rwa [Int.cast_injective hq]
  · exact fun hΦ => ⟨_, rfl, hΦ⟩

lemma pathEvent_move {Φ : ℤ → ℤ → ℤ → Prop} {a a₂ t : ℝ} (ht : 0 ≤ t) {Y Z : AxisZ}
    (h : ∀ s ∈ Ico 0 t, ∀ z, Launch Y (a+s) z ↔ Launch Z (a₂+s) z)
    (hY : PathEvent Φ a t Y) : PathEvent Φ a₂ t Z := by
  obtain ⟨p, hp, hΦ⟩ := hY
  obtain ⟨q, hq, hs, hf, -, hr, -⟩ := panelShift Y Z a a₂ t ht h p hp
  exact ⟨q, hq, by rwa [hs, hf, hr]⟩

/-- The routes of one record over the times (0, t] with ends and reward in Φ. -/
def RouteEvent {S : Type*} [MeasurableSpace S] (X : Diagram S) (Φ : ℤ → ℤ → ℤ → Prop) (t : Time) :
    Set S :=
  {ω | ∃ (cs : List ℤ) (x y q : ℤ),
    Route (X.N ω) (Cell.marks (X.B ω)) 0 x (Ioc 0 t) cs y q ∧ Φ x y q}

/-- A path over the window (-t, 0) of the film is a route of the second record. -/
lemma pathEvent_route {S : Type*} [MeasurableSpace S] (X : Diagram S)
    {Φ : ℤ → ℤ → ℤ → Prop} {t : Time} {w : S × S} (hn : Graphical.good (X.N w.2))
    (h : PathEvent Φ (-(t:ℝ)) t (film X w)) : w.2 ∈ RouteEvent X Φ t := by
  obtain ⟨p, hp, hΦ⟩ := h
  have hp' : p.Across (Cell.stored X.N X.B w.1, Cell.storeField (Cell.fieldOf (X.N w.2) (X.B w.2)))
      none (before (-(t:ℝ))) (before (-((0:Time):ℝ))) := by
    have h0 : before (-((0:Time):ℝ)) = before (-(t:ℝ) + t) := by
      rw [neg_add_cancel, NNReal.coe_zero, neg_zero]
    rw [h0]
    exact hp
  have hw : (p.word, p.finish, p.reward) ∈
      Graphical.routes (X.N w.2) (Cell.marks (X.B w.2)) 0 t p.start := by
    rw [← (passageAgreement (X.N w.2) hn (X.B w.2) _ 0 t zero_le p.start).1]
    exact ⟨p, hp', rfl, rfl⟩
  exact ⟨_, _, _, _, hw, hΦ⟩

/-- **The transport.** -/
theorem film_le {S : Type v} [MeasurableSpace S] (X : Diagram S) (Φ : ℤ → ℤ → ℤ → Prop)
    (a : ℝ) (t : Time) :
    (X.law.prod X.law).real {w | PathEvent Φ a t (film X w)} ≤ X.law.real (RouteEvent X Φ t) := by
  have := X.prob
  have hm := X.clocks
  have hs : Measurable (Cell.stored X.N X.B) := Cell.stored_meas hm
  have hf : Measurable (film X) := hs.prodMap hs
  have hr : ∀ᵐ w ∂X.law.prod X.law, RegularAxis (film X w) :=
    (lineInput.{v}.2.2 X.α X.pos S X.law X.N X.B hm).mono fun _ k => k.1
  obtain ⟨K, -, hK, hP⟩ := axisShift.{v}
  have mp := (hP X.α S X.law X.N X.B hm (a+t) 0).1
  obtain ⟨A, hA⟩ := pathEvent_reads Φ (-(t:ℝ)) t
  have hmu : (X.law.prod X.law).map (film X) =
      (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) :=
    (Measure.map_prod_map X.law X.law hs hs).symm
  have e1 : {w | PathEvent Φ a t (film X w)} =ᵐ[X.law.prod X.law]
      (fun w => K (a+t) 0 (film X w)) ⁻¹' A := by
    filter_upwards [hr] with w hw
    have hk := hK (a+t) 0 _ hw
    have key : ∀ s ∈ Ico (0:ℝ) t, ∀ z,
        Launch (film X w) (a+s) z ↔ Launch (K (a+t) 0 (film X w)) (-(t:ℝ)+s) z := by
      rintro s hs ⟨i, e⟩
      have := hk.2 (-(t:ℝ)+s) i e
      rw [add_zero, show -(t:ℝ) + s + (a+t) = a + s by ring] at this
      rw [this]
      exact ⟨fun q => ⟨by linarith [hs.2], q⟩, fun q => q.2⟩
    exact Iff.trans ⟨pathEvent_move t.2 key,
      pathEvent_move t.2 fun s hs z => (key s hs z).symm⟩ (hA.2 _ hk.1).symm
  have e2 : (film X) ⁻¹' A =ᵐ[X.law.prod X.law] {w | PathEvent Φ (-(t:ℝ)) t (film X w)} := by
    filter_upwards [hr] with w hw
    exact hA.2 _ hw
  have e : (X.law.prod X.law).real {w | PathEvent Φ a t (film X w)} =
      (X.law.prod X.law).real {w | PathEvent Φ (-(t:ℝ)) t (film X w)} := by
    rw [measureReal_congr e1, ← measureReal_congr e2, measureReal_def, measureReal_def,
      ← Measure.map_apply hf hA.1, hmu, ← mp.measure_preimage hA.1.nullMeasurableSet, ← hmu,
      Measure.map_apply hf (mp.measurable hA.1)]
    rfl
  rw [e]
  have hg : ∀ᵐ w ∂X.law.prod X.law, Graphical.good (X.N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event hm.1).mono fun _ h => h.1)
  have hsnd : (X.law.prod X.law).real (univ ×ˢ RouteEvent X Φ t) =
      X.law.real (RouteEvent X Φ t) := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  rw [← hsnd]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hg] with w hw h
  exact ⟨mem_univ _, pathEvent_route X hw h⟩

section Costs

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The cost of a route of duration t / α in launches, times d, is its sticky cost. -/
lemma cost_scaled {t : ℝ} (q : ℤ) :
    X.d * (filmSpeed X * (t / X.α) - q) = pathCost X t q := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hα : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  have := hd.ne'
  simp only [pathCost, Diagram.speed, zero_div, filmSpeed]
  rw [hα]
  field_simp
  ring

/-- A slab of the film with an event on its start and cost gives a panel. -/
lemma slab_le (D : FilmData X) {t : ℝ} (ht : 0 < t) (a : ℝ) (Ψ : ℤ → ℝ → Prop) :
    (X.law.prod X.law).real {w | ∃ p : History, slab a (t / X.α) (film X w) p ∧
      Ψ p.start (X.d * p.cost (filmSpeed X))} ≤
    X.law.real (RouteEvent X (fun x _ q => Ψ x (pathCost X t q)) (X.physical t)) := by
  have := X.prob
  have hT : 0 < t / X.α := div_pos ht X.pos
  have hc : (X.physical t : ℝ) = t / X.α := Real.coe_toNNReal _ hT.le
  refine le_trans ?_ (film_le X (fun x _ q => Ψ x (pathCost X t q)) a (X.physical t))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hsup := D.data.support
  have hq := D.quiet (a + t / X.α)
  rw [D.law, D.read] at hsup hq
  filter_upwards [hsup, hq] with w hw hw' ⟨p, hp, hΨ⟩
  obtain ⟨q, hq, hs, he⟩ := Shells.Interior.cheap_panel (D.data.cut _ hw.1) hT hw' hp (filmSpeed X)
  refine ⟨q, hc ▸ hq, ?_⟩
  have hd : q.duration = t / X.α := Diameter.panel_duration hq
  change Ψ q.start (pathCost X t q.reward)
  rw [← cost_scaled X, ← hd, hs]
  change Ψ p.start (X.d * q.cost (filmSpeed X))
  rw [he]
  exact hΨ

/-- The loss of L:mix-a46 on the film. -/
lemma film_loss (D : FilmData X) {t c H p : ℝ} {y : ℤ} (ht : 0 < t) (a : ℝ)
    (hF : ∃ F, ReadsAs X (lossOn X 0 (0+t) (sitesNear y c) H) false F)
    (hp : p ≤ X.law.real (lossOn X 0 (0+t) (sitesNear y c) H)) :
    (X.law.prod X.law).real {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
      q.start ∈ siteWindow y c ∧ q.cost (filmSpeed X) ≤ H / X.d} ≤ 1 - p := by
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨F, hFm, hF, -⟩ := hF
  have hnull : NullMeasurableSet (lossOn X 0 (0+t) (sitesNear y c) H) X.law :=
    ((Cell.clocks_meas X.clocks) hFm).nullMeasurableSet.congr
      (hF.mono fun ω h => h.symm)
  have h1 := slab_le X D ht a (fun x C => x ∈ siteWindow y c ∧ C ≤ H)
  have e : {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
      q.start ∈ siteWindow y c ∧ q.cost (filmSpeed X) ≤ H / X.d} =
      {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
        (q.start ∈ siteWindow y c ∧ X.d * q.cost (filmSpeed X) ≤ H)} := by
    ext w
    simp only [mem_ofPred_eq, le_div_iff₀' hd]
  rw [e]
  refine h1.trans ?_
  have h2 : RouteEvent X (fun x _ q => x ∈ siteWindow y c ∧ pathCost X t q ≤ H) (X.physical t) ∩
      {ω | Graphical.regular (X.N ω)} ⊆ (lossOn X 0 (0+t) (sitesNear y c) H)ᶜ := by
    rintro ω ⟨⟨cs, x, z, q, hr, hx, hC⟩, hn⟩ hloss
    have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
    have hb : Between X 0 (0+t) (Ioc 0 (X.physical t)) := by
      rw [Between, h0, zero_add]
      exact ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
    have hs : pieceOn X 0 (Ioc 0 (X.physical t)) x z q
        (Ring.Lift.seen x (Ring.Lift.visits x cs)) ω := by
      rw [pieceOn, h0]
      exact ((Ring.dyadicBox (X.N ω) (X.B ω) hn).1 _ _ _ _ _ _).2 ⟨cs, hr, rfl⟩
    have := hloss _ hb x hx z q _ hs
    rw [zero_add, sub_zero] at this
    exact absurd hC (not_le.2 this)
  have hreg : ∀ᵐ ω ∂X.law, Graphical.regular (X.N ω) :=
    (Cell.search_event X.clocks.1).mono fun _ h => h.1.1
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (hreg.mono fun ω h hω => h2 ⟨hω, h⟩))).trans ?_
  change X.law.real (lossOn X 0 (0+t) (sitesNear y c) H)ᶜ ≤ 1 - p
  rw [probReal_compl_eq_one_sub₀ hnull]
  linarith

/-- E:mix-10 on the film: a path from a bin of width 2 A² costs less than -z A / d with small
probability. -/
lemma film_under (D : FilmData X) {t A z ε : ℝ} (ht : 0 < t) (hA : 0 < A) (a : ℝ) (i j : ℤ)
    (hu : X.law.real (X.excess 0 t (1 / A) A 0 t z i j) ≤ ε) :
    (X.law.prod X.law).real {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
      q.start ∈ Icc i j ∧ q.cost (filmSpeed X) < -(z * (A / X.d))} ≤ ε := by
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have h1 := slab_le X D ht a (fun x C => x ∈ Icc i j ∧ C < -(z * A))
  have e : {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
      q.start ∈ Icc i j ∧ q.cost (filmSpeed X) < -(z * (A / X.d))} =
      {w | ∃ q : History, slab a (t / X.α) (film X w) q ∧
        (q.start ∈ Icc i j ∧ X.d * q.cost (filmSpeed X) < -(z * A))} := by
    ext w
    simp only [mem_ofPred_eq]
    refine exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← lt_div_iff₀' hd, neg_div, mul_div_assoc]
  rw [e]
  refine h1.trans (le_trans ?_ hu)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Cell.search_event X.clocks.1] with ω hn ⟨cs, x, y, q, hr, hx, hC⟩
  have hw : q ∈ Cell.weightsAt (X.N ω) (Cell.marks (X.B ω)) 0 (X.physical t) y x := ⟨cs, hr⟩
  have hne : Cell.passage (X.N ω) (Cell.marks (X.B ω)) 0 (X.physical t) y x ≠ ⊥ := fun h => by
    rw [Cell.passage_bot] at h
    exact (h ▸ hw : q ∈ (∅ : Set ℤ))
  obtain ⟨k, hk, -⟩ := Cell.optimal_weight hn.1 zero_le hne
  have hle : q ≤ k := ((Cell.passage_coe hn.1 zero_le).1 hk).2 hw
  refine ⟨t, ⟨ht.le, le_rfl⟩, x, hx, y, X.d * k - X.drift * t + 0 * ((y:ℝ) - x), ⟨k, ?_, rfl⟩, ?_⟩
  · have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
    rw [sub_self, X.slab_start, X.slab_finish le_rfl ht.le, h0, zero_add]
    exact hk
  · have h2 : X.d * q ≤ X.d * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hd.le
    have h3 : 0 ≤ 1 / A / 2 * |(y:ℝ) - x - 0 * t| := by positivity
    simp only [pathCost] at hC
    linarith

end Costs

end TetrominoDeposition.Mix.Interior
