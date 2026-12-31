/-
Le Chen. Chapter 20. Compare two optimizers using the S0 switch. Secant arithmetic
adapted from Cell/SpatialOrder. The input profiles are in uncentred anchor units.
-/
module

public import TetrominoDeposition.Sh.Tests.LocalWord
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Shells Shells.CuttingPlanarity Anchor
open Cell (initialLine)

variable {n : Counts} {s t : Time} {i : ℤ} {f g : Profile ℝ} {p q : History}

lemma history_max (hn : good n) (hst : s ≤ t) (i : ℤ) (f : Profile ℝ) :
    IsGreatest {v : ℝ | ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧
      f p.finish + pay p = v} (Sh.run 1 n full s f t i) := by
  have hh := (((pathMaxima 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).2 s t hst i).2.2.2 f
  constructor
  · obtain ⟨x,r,cs,hcs,he⟩ := hh.1
    obtain ⟨p,hp,hi,hx,_,hv⟩ := (moves_iff hn hst).mp hcs
    exact ⟨p,hp,hi,by rw [hx,hv,he]⟩
  · rintro _ ⟨p,hp,hi,rfl⟩
    exact hh.2 ⟨p.finish,pay p,p.word,(moves_iff hn hst).mpr ⟨p,hp,hi,rfl,rfl,rfl⟩,rfl⟩

lemma value_le (hn : good n) (hst : s ≤ t) (f : Profile ℝ)
    (hp : path n (pre t) (pre s) p) (hi : p.start = i) :
    f p.finish + pay p ≤ Sh.run 1 n full s f t i :=
  (history_max hn hst _ _).2 ⟨_,hp,hi,rfl⟩

lemma exchange_order (hn : good n) (hst : s ≤ t)
    (hp : path n (pre t) (pre s) p) (hip : p.start = i+1)
    (ep : f p.finish + pay p = Sh.run 1 n full s f t (i+1))
    (hq : path n (pre t) (pre s) q) (hiq : q.start = i)
    (eq : g q.finish + pay q = Sh.run 1 n full s g t i) (h : p.finish ≤ q.finish) :
    Sh.run 1 n full s f t (i+1) - Sh.run 1 n full s f t i ≤
    Sh.run 1 n full s g t (i+1) - Sh.run 1 n full s g t i := by
  obtain ⟨cut,H⟩ := geometry n hn
  have hs := (H _ _ (span_pre hst)).2 q p hq hp
  obtain ⟨c,hc⟩ := hs.1 (by omega) h
  obtain ⟨hu,hv,he⟩ := hs.2 c hc
  have hu' := (meet_join cut hq hp hc).2
  have hv' := (meet_join cut hp hq (meet_symm hc)).2
  have ha := value_le hn hst f hu (hu'.1.trans hiq)
  have hb := value_le hn hst g hv (hv'.1.trans hip)
  rw [hu'.2.1] at ha
  rw [hv'.2.1] at hb
  linarith only [ha,hb,he,ep,eq]

lemma bond_mono (hn : good n) (t l : Time) (i : ℤ) {u v : ℝ} (huv : u ≤ v) :
    bond n t l u i ≤ bond n t l v i := by
  have hst : t-l ≤ t := tsub_le_self
  obtain ⟨p,hp,hip,ep⟩ := (history_max hn hst (i+1) (initialLine u)).1
  obtain ⟨q,hq,hiq,eq⟩ := (history_max hn hst i (initialLine v)).1
  rcases le_total p.finish q.finish with h|h
  · exact exchange_order hn hst hp hip ep hq hiq eq h
  change Sh.run 1 n full (t-l) (initialLine u) t (i+1) - Sh.run 1 n full (t-l) (initialLine u) t i ≤
    Sh.run 1 n full (t-l) (initialLine v) t (i+1) - Sh.run 1 n full (t-l) (initialLine v) t i
  have a := value_le hn hst (initialLine v) hp hip
  have b := value_le hn hst (initialLine u) hq hiq
  have hx : (q.finish : ℝ) ≤ p.finish := by exact_mod_cast h
  simp only [initialLine] at ep eq a b ⊢
  nlinarith only [a,b,ep,eq,mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hx)]

lemma near_best (hn : good n) (hst : s ≤ t) {u μ ε : ℝ}
    (hf : ∀ y : ℤ, |f y - u*y - μ| ≤ ε)
    (ep : f p.finish + pay p = Sh.run 1 n full s f t i) :
    Sh.run 1 n full s (initialLine u) t i - 2*ε ≤ u*p.finish + pay p := by
  obtain ⟨q,hq,hqi,eq⟩ := (history_max hn hst i (initialLine u)).1
  have hl := value_le hn hst f hq hqi
  change u*q.finish + pay q = _ at eq
  linarith only [eq,ep,hl,(abs_le.mp (hf q.finish)).1,(abs_le.mp (hf p.finish)).2]

theorem ordered_runs (hn : good n) (hst : s ≤ t) {w β z μ ν ε S vw vβ vz : ℝ} (h₁ : w < β) (h₂ : β < z)
    (hf : ∀ y : ℤ, |f y - w*y - μ| ≤ ε) (hg : ∀ y : ℤ, |g y - z*y - ν| ≤ ε)
    (sw : |Sh.run 1 n full s (initialLine w) t (i+1) - w*((i+1:ℤ):ℝ) - S*vw| ≤ ε)
    (sβ₁ : |Sh.run 1 n full s (initialLine β) t (i+1) - β*((i+1:ℤ):ℝ) - S*vβ| ≤ ε)
    (sβ₀ : |Sh.run 1 n full s (initialLine β) t i - β*(i:ℝ) - S*vβ| ≤ ε)
    (sz : |Sh.run 1 n full s (initialLine z) t i - z*(i:ℝ) - S*vz| ≤ ε)
    (gap : S*((vβ-vw)/(β-w)) + 4*ε/(β-w) + 1 ≤ S*((vz-vβ)/(z-β)) - 4*ε/(z-β)) :
    Sh.run 1 n full s f t (i+1) - Sh.run 1 n full s f t i ≤
      Sh.run 1 n full s g t (i+1) - Sh.run 1 n full s g t i := by
  obtain ⟨p,hp,hip,ep⟩ := (history_max hn hst (i+1) f).1
  obtain ⟨q,hq,hiq,eq⟩ := (history_max hn hst i g).1
  have a₁ := near_best hn hst hf ep
  have a₂ := value_le hn hst (initialLine β) hp hip
  have b₁ := near_best hn hst hg eq
  have b₂ := value_le hn hst (initialLine β) hq hiq
  have c₁ := abs_le.1 sw
  have c₂ := abs_le.1 sβ₁
  have c₃ := abs_le.1 sβ₀
  have c₄ := abs_le.1 sz
  simp only [initialLine] at a₁ a₂ b₁ b₂
  push_cast at c₁ c₂ a₁ a₂
  have pw : 0 < β-w := sub_pos.2 h₁
  have pz : 0 < z-β := sub_pos.2 h₂
  have up : (p.finish:ℝ) - (i+1) ≤ S*((vβ-vw)/(β-w)) + 4*ε/(β-w) := by
    rw [mul_div_assoc', ← add_div, le_div_iff₀ pw]
    nlinarith
  have lo : S*((vz-vβ)/(z-β)) - 4*ε/(z-β) ≤ (q.finish:ℝ) - i := by
    rw [mul_div_assoc', ← sub_div, div_le_iff₀ pz]
    nlinarith
  have hyx : p.finish ≤ q.finish := by
    have : (p.finish:ℝ) ≤ q.finish := by linarith
    exact_mod_cast this
  exact exchange_order hn hst hp hip ep hq hiq eq hyx

end TetrominoDeposition.Sh.AnchorTest
