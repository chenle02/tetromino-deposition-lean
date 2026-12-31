/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Translations preserve
both layers and all bar rewards. The path transport adapts Shells.HistoryJoin.Slide.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofWeighted
public import TetrominoDeposition.Shells.HistoryJoin.Slide
public import TetrominoDeposition.Shells.Intervals.Extend

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open PanelShift
open HistoryJoin (slide_layer slide_required)

variable {X Y : AxisZ} {l m r v K : ℝ} {a b : Layer} {x y : ℤ}

lemma carry_cost (r v : ℝ) (p : History) : cost v (carry r p) = cost v p := by
  have he : Bar.actionReward ∘ PanelShift.entry r = Bar.actionReward := rfl
  rw [cost, cost, carry_duration]
  simp only [pay, Bar.historyReward, carry, List.map_map, he]

lemma carry_finish (r : ℝ) (p : History) : (carry r p).finish = p.finish :=
  carry_site r p p.last

lemma carry_displacement (r : ℝ) (p : History) :
    (carry r p).displacement = p.displacement := by
  rw [History.displacement, History.displacement, carry_finish]
  rfl

lemma carry_across (h : ∀ t ∈ Icc l m, ∀ z, Launch X t z ↔ Launch Y (t+r) z)
    {p : History} (ha : l ≤ time a) (hb : time b ≤ m) (hp : p.Across X none a b) :
    (carry r p).Across Y none (slide r a) (slide r b) := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,rfl,rfl⟩ := hp
  refine ⟨⟨slide_layer h₁,slide_layer h₂,slide_le.mpr h₃,carry_ordered r h₄,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hok,hu,z,hl,hz⟩ := h₅ c hc
    refine ⟨hok,slide_le.mpr hu,slide r z,slide_le.mpr hl,?_⟩
    rw [carry_site]
    exact slide_required h (ha.trans (time_mono hl)) ((time_mono hu).trans hb) hz
  · intro c d z hc hd hq
    have h₇ : p.first ≤ slide (-r) c := lower_pull hc
    have h₈ : slide (-r) d ≤ p.last := upper_pull hd
    have hback : ∀ t ∈ Icc (l+r) (m+r), ∀ z, Launch Y t z ↔ Launch X (t+-r) z := by
      intro t ht z
      have := h (t+-r) ⟨by linarith [ht.1],by linarith [ht.2]⟩ z
      rw [neg_add_cancel_right] at this
      exact this.symm
    have hq' := slide_required (r := -r) hback
      (by have : l ≤ time c + -r := ha.trans (time_mono h₇); linarith)
      (by have : time d + -r ≤ m := (time_mono h₈).trans hb; linarith) hq
    have he : (carry r p).site c = p.site (slide (-r) c) := by
      rw [← carry_site r p,slide_undo]
    rw [he] at hq'
    obtain ⟨g,hg,hg',hz⟩ := h₆ _ _ z h₇ h₈ hq'
    refine ⟨PanelShift.entry r g,List.mem_map.mpr ⟨g,hg,rfl⟩,?_,hz⟩
    change slide r g.post = d
    rw [hg',slide_undo]

/-- A clock record giving the launches before the fixed new origin r. -/
def Aligned (n : Counts) (X : AxisZ) (r : ℝ) : Prop :=
  ∀ t : ℝ, t < 0 → ∀ z, Launch (Anchor.axis n) t z ↔ Launch X (t+r) z

variable {n : Counts}

lemma Aligned.pull (h : Aligned n X r) {p : History} (hb : time b < r)
    (hp : p.Across X none a b) :
    path n (slide (-r) a) (slide (-r) b) (carry (-r) p) := by
  refine carry_across (l := time a) (m := time b) ?_ le_rfl le_rfl hp
  intro t ht z
  have e := h (t + -r) (by linarith [ht.2]) z
  rw [neg_add_cancel_right] at e
  exact e.symm

lemma Aligned.push (h : Aligned n X r) (hb : time b < r)
    (hc : connect v n (slide (-r) a) (slide (-r) b) x y K) :
    Reach X v a b x y K := by
  obtain ⟨p,hp,hs,hf,hcost⟩ := hc
  have hx := carry_across (X := Anchor.axis n) (Y := X) (r := r)
    (l := time a + -r) (m := time b + -r)
    (fun t ht => h t (by linarith [ht.2])) le_rfl le_rfl hp
  rw [slide_undo, slide_undo] at hx
  exact ⟨carry r p,hx,hs,(carry_finish _ _).trans hf,by rwa [carry_cost]⟩

lemma shifted_span (r : ℝ) (ha : IsLayer none a) (hb : IsLayer none b)
    (hab : a ≤ b) (ht : time b ≤ r) :
    Anchor.Span (slide (-r) a) (slide (-r) b) := by
  refine ⟨slide_layer ha,slide_layer hb,slide_le.mpr hab,?_⟩
  apply Shells.Intervals.le_after
  change time b + -r ≤ -((0 : Time) : ℝ)
  rw [NNReal.coe_zero]
  linarith

lemma shifted_panel {e M t : ℝ} (ha : IsLayer none a) (hb : IsLayer none b)
    (hl : time a = e) (hr : time b = e+M*t) (ht : 0 < M*t) :
    panel 1 M t (slide (-(e+M*t+1)) a) (slide (-(e+M*t+1)) b) := by
  refine ⟨shifted_span _ ha hb (earlier (by linarith : time a < time b)).le (by linarith),
    ?_, ?_⟩
  · change time a + _ = _
    rw [NNReal.coe_one]
    linarith
  · change time b + _ = _
    rw [NNReal.coe_one]
    linarith

end TetrominoDeposition.Sh.Upright.Slab
