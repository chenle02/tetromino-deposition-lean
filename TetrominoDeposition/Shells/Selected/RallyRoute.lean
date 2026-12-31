/-
Le Chen. Use the winner between meetings without changing either exterior history. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Common
public import TetrominoDeposition.Shells.Selected.RallyReplace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {p q : History} {a b : Layer} {T : ℝ} {m : ℕ}
  {site : Fin m → ℤ} {r : Fin m → ℝ}

lemma whole : slab 0 T X p ↔ p.Across X none (before 0) (after T) := by
  rw [slab,zero_add]

lemma interval (hp : p.Across X none (before 0) (after T))
    (ha : p.On none a) : a ∈ Icc (before 0) (after T) := by
  rw [← hp.2.1,← hp.2.2]
  exact ha.2

lemma route (h : Cutting X) (hp : slab 0 T X p) (hq : Chosen T site r true X q)
    (ha : p.MeetsAt q none a) (hb : p.MeetsAt q none b)
    (hl : before (0.40*T) ≤ a) (hc : centre T ∈ Icc a b)
    (hr : b ≤ after (0.49*T)) (hu : after (0.49*T) ≤ after T) :
    Reroute T X p (q.site (centre T)) := by
  have hp' := whole.mp hp
  have hq' := whole.mp (chosen_slab hq)
  have hlo := (interval hp' ha.1).1
  have hhi := (interval hp' hb.1).2
  have hab := hc.1.trans hc.2
  have hwp := within hp' hlo hab hhi
  have hwq := within hq' hlo hab hhi
  obtain ⟨ha',_,e₁⟩ := ha
  obtain ⟨hb',_,e₂⟩ := hb
  obtain ⟨h₁,h₂,h₃⟩ := splice_restrict h hp'.1 ha'.1 hb'.1 hwp
  obtain ⟨h₄,h₅,h₆⟩ := splice_restrict h hq'.1 ha'.1 hb'.1 hwq
  obtain ⟨z,hz,hs,_,he⟩ := splice_replace h hq' hwq h₁ (h₂.trans e₁) (h₃.trans e₂)
  have hopt := chosen_max hq (whole.mpr hz) hs
  obtain ⟨w,hw,hi,hj,hk,he₁,he₂,he₃⟩ :=
    replace_middle h hp' hwp h₄ (h₅.trans e₁.symm) (h₆.trans e₂.symm)
  refine ⟨w,whole.mpr hw,hi.symm,hj.symm,by omega,?_,?_,?_⟩
  · exact same_site h hw.1 hq'.1 ha'.1 hb'.1 (within hw hlo hab hhi) hwq he₂ hc
  · have hin : before 0 ∈ Icc (before 0) a := ⟨le_rfl,hlo⟩
    rw [← nested h hw.1 (start_layer hw) ha'.1
      (within hw le_rfl hlo (hab.trans hhi)) hin hl,he₁]
    exact nested h hp'.1 (start_layer hp') ha'.1
      (within hp' le_rfl hlo (hab.trans hhi)) hin hl
  · have hin : after (0.49*T) ∈ Icc b (after T) := ⟨hr,hu⟩
    rw [← nested h hw.1 hb'.1 (end_layer hw)
      (within hw (hlo.trans hab) hhi le_rfl) hin le_rfl,he₃]
    exact nested h hp'.1 hb'.1 (end_layer hp')
      (within hp' (hlo.trans hab) hhi le_rfl) hin le_rfl

end Rally

end TetrominoDeposition.Shells.Selected
