/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Shrink the cylinder without losing either path.
Adapted from Exchange.OptionsFail using the integer numerator of the bar reward. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFailureEvent
public import TetrominoDeposition.Exchange.OptionsFail

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Exchange.FailBox (window_mono)
variable {m : ℕ} {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {X : AxisZ} {p q : History}

/-- In a smaller class a maximum is attained, if it is in the larger one: rewards are
quarter integers and there are finitely many prices, so few scores lie above a given one. -/
lemma attained_sub {P Q : History → Prop} (hPQ : ∀ p, Q p → P p) {M s : ℝ}
    (hM : Opt P (Pairs ends r) ↑M) (hs : Runs Q (Pairs ends r) p s) :
    ∃ z : ℝ, z ≤ M ∧ Opt Q (Pairs ends r) ↑z := by
  have hm := (opt_iff.mp hM).2
  let Z := {t : ℝ | (∃ q, Runs Q (Pairs ends r) q t) ∧ s ≤ t}
  have hZ : Z.Finite := by
    have hf : (⋃ k : Fin m, (fun j : ℤ => r k + (j:ℝ)/4) '' Icc ⌈4*(s - r k)⌉ ⌊4*(M - r k)⌋).Finite :=
      finite_iUnion fun k => (finite_Icc _ _).image _
    refine hf.subset ?_
    rintro t ⟨⟨q,hq⟩,hst⟩
    have htM := hm q t ⟨hPQ q hq.1,hq.2⟩
    obtain ⟨-,x,⟨k,-,rfl⟩,rfl⟩ := hq
    unfold pay at hst htM
    refine mem_iUnion.mpr ⟨k,Bar.historyReward q,⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,rfl⟩ <;> linarith
  obtain ⟨z,hz,hzm⟩ := hZ.exists_maximalFor id Z ⟨s,⟨p,hs⟩,le_rfl⟩
  have hmax : ∀ t ∈ Z, t ≤ z := fun t ht => by
    by_contra! hh
    exact absurd (hzm ht hh.le) (not_le.mpr hh)
  obtain ⟨q,hq⟩ := hz.1
  refine ⟨z,hm q z ⟨hPQ q hq.1,hq.2⟩,opt_iff.mpr ⟨⟨q,hq⟩,fun q' t ht => ?_⟩⟩
  rcases le_total s t with h | h
  · exact hmax t ⟨⟨q',ht⟩,h⟩
  · exact h.trans hz.2

/-- A tested path is tested in a narrower cylinder that still contains it. -/
lemma retained_sub {a t y W W' w w' b b' : ℝ} (hW : W' ≤ W) (hw : w ≤ w') (hw' : w' ≤ W')
    (hb : b ≤ b') (h : Cylinder.Retained a t y W w b ends r X p) :
    Cylinder.Retained a t y W' w' b' ends r X p := by
  obtain ⟨hpath,⟨s,M,hs,hM,hd⟩,hc⟩ := h
  have hc' : p.Confined none (siteWindow y w') := fun c hp => window_mono hw (hc c hp)
  have hs' : Runs (Interior.Confined a t y W' X) (Pairs ends r) p s :=
    ⟨⟨hpath.1,fun c hp => window_mono hw' (hc' c hp)⟩,hs⟩
  obtain ⟨z,hz,hm⟩ := attained_sub (P := Interior.Confined a t y W X)
    (fun q hq => ⟨hq.1,fun c hp => window_mono hW (hq.2 c hp)⟩) (M := M) (.inr ⟨_,hM,rfl⟩) hs'
  exact ⟨hs'.1,⟨s,z,hs,⟨(opt_iff.mp hm).1,fun _ ⟨q,hq⟩ => (opt_iff.mp hm).2 q _ hq⟩,by linarith⟩,hc'⟩

lemma fail_sub {a t y W W' w w' b b' h h' l : ℝ} (hW : W' ≤ W) (hw : w ≤ w') (hw' : w' ≤ W')
    (hb : b ≤ b') (hh : h' ≤ h) (hf : Cylinder.Fail a t y W w b h l ends r X) :
    Cylinder.Fail a t y W' w' b' h' l ends r X := by
  obtain ⟨p,q,hp,hq,hn⟩ := hf
  refine ⟨p,q,retained_sub hW hw hw' hb hp,retained_sub hW hw hw' hb hq,fun hk => hn ⟨?_,hk.2⟩⟩
  exact fun c h1 h2 => (hk.1 c h1 h2).trans hh

end TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice
