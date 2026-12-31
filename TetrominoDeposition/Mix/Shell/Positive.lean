/-
Le Chen. L:mix-shell, the dictionary on the positive side of the axis. The clocks there run
with the paths, and the cost bounds read them against the paths. So the origin is moved to the
outer end T of the shell (`Shells.axisShift`): the times s < t ≤ T become the ages T - t < T -
s of the turned field, the law of the clocks is kept, and the dictionary of the negative side
applies. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Negative
public import TetrominoDeposition.Shells.PanelShift.Closure
import TetrominoDeposition.Shells.AxisShift.Closure
import TetrominoDeposition.Shells.CuttingPlanarity.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts Time good)
open Cell (AxisZ Bits storeField fieldOf stored)
open Shells (History Layer Endpoints Launch RegularAxis Cutting IsLayer time)
open Shells.PanelShift (slide carry entry)

/-! ### Moving a path in time -/

section Carry

variable {Y Z : AxisZ} {a c : Layer} {r : ℝ} {x y q : ℤ} {p : History}

lemma slide_back (r : ℝ) (c : Layer) : slide (-r) (slide r c) = c := by
  simpa using Shells.PanelShift.slide_undo (-r) c

lemma slide_layer (h : IsLayer none c) : IsLayer none (slide r c) := by
  rcases h with h | h | ⟨h, -⟩
  · rw [h]; exact .inl rfl
  · rw [h]; exact .inr (.inl rfl)
  · exact absurd rfl h

/-- A path moves with the launches between its two ends, whichever layers these are. -/
lemma carry_endpoints
    (h : ∀ u z, a ≤ Shells.before u → Shells.after u ≤ c → (Launch Y u z ↔ Launch Z (u+r) z))
    (hp : Endpoints Y none a c x y p) :
    Endpoints Z none (slide r a) (slide r c) x y (carry r p) := by
  obtain ⟨⟨⟨v1, v2, v3, v4, v5, v6⟩, rfl, rfl⟩, rfl, rfl⟩ := hp
  refine ⟨⟨⟨slide_layer v1, slide_layer v2, Shells.PanelShift.slide_le.2 v3,
    Shells.PanelShift.carry_ordered r v4, ?_, ?_⟩, rfl, rfl⟩, rfl,
    Shells.PanelShift.carry_site r p p.last⟩
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    obtain ⟨hok, hu, l, hl, hx⟩ := v5 d hd
    refine ⟨hok, Shells.PanelShift.slide_le.2 hu, slide r l, Shells.PanelShift.slide_le.2 hl, ?_⟩
    rw [Shells.PanelShift.carry_site]
    obtain ⟨u, e, hq, h1, h2, h3⟩ := Shells.PanelShift.required_launch hx
    refine .inl ⟨u+r, e, (h u _ (h1 ▸ hl) (h2 ▸ hu)).1 hq, ?_, ?_, h3⟩
    · rw [h1]; rfl
    · change slide r d.post = _
      rw [h2]; rfl
  · intro l m z hl hm hreq
    obtain ⟨u, e, hq, rfl, rfl, rfl⟩ := Shells.PanelShift.required_launch hreq
    clear hreq
    have eb : Shells.before u = slide r (Shells.before (u-r)) := by
      rw [Shells.PanelShift.slide_before, sub_add_cancel]
    have ea : Shells.after u = slide r (Shells.after (u-r)) := by
      rw [Shells.PanelShift.slide_after, sub_add_cancel]
    have hs : (carry r p).site (Shells.before u) = p.site (Shells.before (u-r)) := by
      rw [eb, Shells.PanelShift.carry_site]
    rw [hs] at hq ⊢
    rw [eb] at hl
    rw [ea] at hm
    have hl' := Shells.PanelShift.slide_le.1 hl
    have hm' := Shells.PanelShift.slide_le.1 hm
    have hq' := (h (u-r) _ hl' hm').2 (by rwa [sub_add_cancel])
    obtain ⟨d, hd, h1, h2⟩ := v6 _ _ _ hl' hm' (.inl ⟨u-r, e, hq', rfl, rfl, rfl⟩)
    refine ⟨entry r d, List.mem_map.2 ⟨d, hd, rfl⟩, ?_, h2⟩
    change slide r d.post = _
    rw [h1, ea]

lemma carry_iff
    (h : ∀ u z, a ≤ Shells.before u → Shells.after u ≤ c → (Launch Y u z ↔ Launch Z (u+r) z)) :
    (∃ p, Endpoints Y none a c x y p ∧ p.reward = q) ↔
      ∃ p, Endpoints Z none (slide r a) (slide r c) x y p ∧ p.reward = q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, carry_endpoints h hp, Shells.PanelShift.carry_reward r p⟩
  · rintro ⟨p, hp, rfl⟩
    have k := carry_endpoints (r := -r) (Z := Y) (fun u z h1 h2 => ?_) hp
    · rw [slide_back, slide_back] at k
      exact ⟨_, k, Shells.PanelShift.carry_reward (-r) p⟩
    · have eb : Shells.before u = slide r (Shells.before (u + -r)) := by
        rw [Shells.PanelShift.slide_before, neg_add_cancel_right]
      have ea : Shells.after u = slide r (Shells.after (u + -r)) := by
        rw [Shells.PanelShift.slide_after, neg_add_cancel_right]
      rw [eb] at h1
      rw [ea] at h2
      have := h (u + -r) z (Shells.PanelShift.slide_le.1 h1) (Shells.PanelShift.slide_le.1 h2)
      rw [neg_add_cancel_right] at this
      exact this.symm

end Carry

/-! ### The turned field -/

/-- Z shows the launches of Y from the new origin T. A launch of Y at T itself is not seen. -/
def Turned (T : ℝ) (Y Z : AxisZ) : Prop :=
  RegularAxis Z ∧ ∀ u z, Launch Z u z ↔ u ≠ 0 ∧ Launch Y (u+T) z

universe v

/-- One measurable choice of the turned field, which keeps the law of the field. -/
theorem turn : ∃ C : ℝ → AxisZ → AxisZ, (∀ T, Measurable (C T)) ∧
    (∀ T Y, RegularAxis Y → Turned T Y (C T Y)) ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ),
      let Q := X.law.map (stored X.N X.B)
      MeasurePreserving (C T) (Q.prod Q) (Q.prod Q) := by
  obtain ⟨C, hC, hL, hP⟩ := Shells.axisShift.{v}
  refine ⟨fun T => C T 0, fun T => hC.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id)), fun T Y hY => ⟨(hL T 0 Y hY).1, ?_⟩, ?_⟩
  · rintro u ⟨i, e⟩
    simpa using (hL T 0 Y hY).2 u i e
  · intro S _ X T
    have := X.prob
    exact (hP X.α S X.law X.N X.B X.clocks T 0).1

/-! ### The dictionary -/

variable {n : Counts} {b : Bits} {Y Z : AxisZ} {T s t : ℝ} {a c : Layer}

/-- **The dictionary on the positive side.** The clocks are those of the turned field, and the
times s < t ≤ T are its ages T - t < T - s. -/
theorem positive_side (hZ : Turned T Y Z) (hn : good n)
    (hb : Z.2 = storeField (fieldOf n b)) (hst : s < t) (htT : t ≤ T) (hT : ∀ z, ¬ Launch Y T z)
    (ha : a = Shells.before s ∨ a = Shells.after s)
    (hd : c = Shells.before t ∨ c = Shells.after t) :
    ∃ w, Ioo (T-t).toNNReal (T-s).toNNReal ⊆ w ∧ w ⊆ Icc (T-t).toNNReal (T-s).toNNReal ∧
      Shows n b Y a c (T-t).toNNReal w := by
  have es : -(((T-s).toNNReal : ℝ≥0) : ℝ) = s + -T := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  have et : -(((T-t).toNNReal : ℝ≥0) : ℝ) = t + -T := by
    rw [Real.coe_toNNReal _ (by linarith)]; ring
  have move : ∀ u z, Launch Y u z ↔ Launch Z (u + -T) z := by
    intro u z
    rw [hZ.2, neg_add_cancel_right]
    refine ⟨fun h => ⟨fun h0 => ?_, h⟩, And.right⟩
    have : u = T := by linarith
    exact hT z (this ▸ h)
  obtain ⟨w, h1, h2, h3⟩ := negative_side (a := slide (-T) a) (c := slide (-T) c) hZ.1
    (Shells.cuttingPlanarity Z hZ.1).1 hn hb
    ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (by linarith : T - t < T - s))
    (fun _ z h => ((hZ.2 0 z).1 h).1 rfl)
    (by rw [es]; exact ha.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl)
    (by rw [et]; exact hd.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl)
  exact ⟨w, h1, h2, fun x y q => (carry_iff fun u z _ _ => move u z).trans (h3 x y q)⟩

end TetrominoDeposition.Mix.Shell
