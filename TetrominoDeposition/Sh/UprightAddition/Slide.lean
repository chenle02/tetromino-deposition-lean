/-
Le Chen. T:sh-order, I11c. Move an arbitrary subinterval of a closed time slab. Book, Chapter
20. Adapts Sh.UprightMeet.Translate.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Translate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

open PanelShift
open Trace.Meet (slide_layer translate_required)

variable {p : History} {X Y : AxisZ} {a b r : ℝ}

lemma translate_segment (h : ∀ t, a ≤ t → t ≤ b → ∀ k, Launch X t k ↔ Launch Y (t+r) k)
    (hp : p.Valid X none) (ha : before a ≤ p.first) (hb : p.last ≤ after b) :
    (carry r p).Valid Y none := by
  have hf : before (a+r) ≤ (carry r p).first := slide_le.mpr ha
  have hl : (carry r p).last ≤ after (b+r) := slide_le.mpr hb
  refine ⟨slide_layer _ hp.1,slide_layer _ hp.2.1,slide_le.mpr hp.2.2.1,
    carry_ordered r hp.2.2.2.1,?_,?_⟩
  · intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hok,hu,x,hx,he⟩ := hp.2.2.2.2.1 c hc
    refine ⟨hok,slide_le.mpr hu,slide r x,slide_le.mpr hx,?_⟩
    rw [carry_site]
    exact translate_required h (ha.trans hx) (hu.trans hb) he
  · intro x y z hx hy hrq
    have hb : ∀ t, a+r ≤ t → t ≤ b+r → ∀ k, Launch Y t k ↔ Launch X (t + -r) k := by
      intro t ht hu k
      have he := h (t + -r) (by linarith) (by linarith) k
      rwa [add_assoc,neg_add_cancel,add_zero,iff_comm] at he
    have hback := translate_required hb (hf.trans hx) (hy.trans hl) hrq
    have he : (carry r p).site x = p.site (slide (-r) x) := by rw [← carry_site r p,slide_undo]
    rw [he] at hback
    obtain ⟨d,hd,hy',hz⟩ := hp.2.2.2.2.2 _ _ z (lower_pull hx) (upper_pull hy) hback
    refine ⟨PanelShift.entry r d,List.mem_map.mpr ⟨d,hd,rfl⟩,?_,hz⟩
    change slide r d.post = y
    rw [hy',slide_undo]

lemma finish_carry (r : ℝ) (p : History) : (carry r p).finish = p.finish :=
  carry_site r p p.last

lemma confined_carry (r : ℝ) {I : Set ℤ} (h : p.Confined none I) :
    (carry r p).Confined none I := by
  intro x hx
  have he : (carry r p).site x = p.site (slide (-r) x) := by
    rw [← carry_site r p,slide_undo]
  rw [he]
  exact h _ ⟨slide_layer _ hx.1,lower_pull hx.2.1,upper_pull hx.2.2⟩

lemma centred_carry (r v : ℝ) (p : History) :
    centred v (carry r p) = centred v p := by
  rw [centred,centred,cost,cost,carry_duration,Trace.Meet.translate_pay]

end TetrominoDeposition.Sh.Upright.Addition
