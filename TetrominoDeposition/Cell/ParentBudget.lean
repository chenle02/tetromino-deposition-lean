/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClipBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : MarkedClocks α ρ frames flags)

include hc in
lemma RecordModel.parent_budget
    (hp : RecordModel P ρ J D (rampTail b m z q ∘ recordScore T w) X)
    (hl : (n:Time)*l = s) (hh : H < z/q)
    (hb : 0 < B) (hs : B ≤ 2*S) (hd : 1 ≤ D₀)
    (hr : 0 < R) (hπ : 0 < π) (hn : (j:ℝ)*n ≤ R)
    (hx : rampMoment P ((rampTail b m z q ∘ recordScore T w) ∘ D) z q π D₀ S)
    (hg : ∀ i < j, (P.prod P).real {p |
      H < |replacementDiff D (recordScore T w) ((i:Time)*s) s p|} ≤ R^(-(10000:ℝ))*π)
    (W L : ℕ) :
    let Φ := rampTail b m z q ∘ recordScore T w
    let V := fun i k : ℕ => averageSlide
      (clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B) ((i:Time)*s+(k:Time)*l) l W L ∘ D
    let I := fun i : ℕ => parentTest P D (recordScore T w) b m z q ((i:Time)*s) s ∘ D
    across j n (fun i k => |pairing P (Φ ∘ D) (V i k)-pairing P (Φ ∘ D) (I i * V i k)|) ≤
      8*D₀*R^(-(4999:ℝ))*S^2*π := by
  intro Φ V I
  rw [show -(4999:ℝ) = 1+(-5000:ℝ) by norm_num]
  apply sum_clip_price hr (by linarith : 0 < D₀) hπ hn
  intro i hi k hk
  have hy := changed_law hc hp.law hp.records T ((i:Time)*s) s w
  have hv : MemLp (V i k) 2 P := (hp.slot_small hc hl hk ((i:Time)*s) hb.le W L).2.1
  exact insert_parent hy hh hr hπ hd hb hs (hg i hi) hv (fun ω =>
    slide_bound (clip_uniform P D Φ _ _ _ _ hb.le) _ _ _ _ (D ω)) hx

end Chord

end TetrominoDeposition.Cell
