/-
Le Chen. Slide a history along the axis with either layer at each end. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.HistoryJoinTarget
public import TetrominoDeposition.Shells.PanelShift.Closure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.HistoryJoin

open Cell (AxisZ)
open PanelShift

variable {X Y : AxisZ} {l m r v K : ℝ} {a b : Layer} {x y : ℤ}

lemma time_mono {c d : Layer} (h : c ≤ d) : time c ≤ time d := by
  rcases Prod.Lex.le_iff.mp h with h|h
  · exact h.le
  · exact h.1.le

lemma slide_layer {c : Layer} (h : IsLayer none c) : IsLayer none (slide r c) := by
  rcases h with e|e|e
  · left; rw [e]; rfl
  · right; left; rw [e]; rfl
  · exact absurd rfl e.1

lemma slide_required (h : ∀ t ∈ Icc l m, ∀ z, Launch X t z ↔ Launch Y (t+r) z)
    {c d : Layer} {i : ℤ} {z : Option Cell.Tag} (hc : l ≤ time c) (hd : time d ≤ m)
    (hq : Required X none i c d z) : Required Y none i (slide r c) (slide r d) z := by
  obtain ⟨t,e,hL,rfl,rfl,rfl⟩ := required_launch hq
  exact .inl ⟨t+r,e,(h t ⟨hc,hd⟩ _).mp hL,rfl,rfl,rfl⟩

lemma slide_connected (h : ∀ t ∈ Icc l m, ∀ z, Launch X t z ↔ Launch Y (t+r) z)
    (ha : l ≤ time a) (hb : time b ≤ m) (hc : Connected X v a b x y K) :
    Connected Y v (slide r a) (slide r b) x y K := by
  obtain ⟨p,⟨⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,rfl,rfl⟩,hx,hy,hK⟩ := hc
  refine ⟨carry r p,⟨⟨slide_layer h₁,slide_layer h₂,slide_le.mpr h₃,carry_ordered r h₄,
    ?_,?_⟩,rfl,rfl⟩,hx,(carry_site r p p.last).trans hy,?_⟩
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
    refine ⟨entry r g,List.mem_map.mpr ⟨g,hg,rfl⟩,?_,hz⟩
    change slide r g.post = d
    rw [hg',slide_undo]
  · rw [History.cost,carry_duration,carry_reward]
    exact hK

end TetrominoDeposition.Shells.HistoryJoin
