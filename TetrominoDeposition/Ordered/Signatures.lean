module

public import TetrominoDeposition.Ordered.InterfacesTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X F A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {P : Measure Ω} {m b : ℕ} {ε η c M S D R C q : ℝ}

variable {p : Patch Ω F A Y} {w : Weights Ω}

lemma Patch.Operations.fixed (h : p.Operations P ν ρ w) (hw : p.Windows P w)
    (hs : ∀ x, p.r.swap x ∈ p.r.shell ↔ x ∈ p.r.shell) :
    FixedLaws P ν w p.r := by
  refine ⟨h.swap, h.twice, h.fill, h.overwrite, h.flip, h.commute, h.shell, hs, h.windows,
    h.permute, h.original, h.assign, ?_⟩
  filter_upwards [hw.pair] with x hx
  intro hj i
  obtain ⟨hwork, _, heq⟩ := (h.window_test x i).mp (hj i)
  exact hx i (hwork false) (hwork true) heq

lemma Patch.Operations.joint (h : p.Operations P ν ρ w) {x y : Ω} (ha : p.aligned x y) :
    y ∈ p.r.joint := by
  intro i
  apply (h.window_test y i).mpr
  have hf := ha false i
  have ht := ha true i
  exact ⟨fun k => (ha k i).1, hf.2.2.symm ▸ hf.2.1, hf.2.2.trans ht.2.2.symm⟩

lemma Patch.Operations.original_pair (h : p.Operations P ν ρ w)
    {x y : Ω} (ha : p.aligned x y) : (x,y) ∈ p.d.arrays := by
  apply (h.array_test x y).mpr
  exact fun k => ⟨(ha k k).2.1, (ha k k).2.2.symm⟩

lemma Patch.Operations.trial_factor (h : p.Operations P ν ρ w) {x y : Ω}
    (hfill : ∀ f, p.r.fill x f = p.r.fill y f) :
    x ∈ p.d.exterior ν ρ q p.r ↔ y ∈ p.d.exterior ν ρ q p.r := by
  obtain ⟨ho, hg, hc⟩ := h.outside x y hfill
  have he : chance ρ (p.d.pass ν p.r) x = chance ρ (p.d.pass ν p.r) y := by
    unfold chance
    congr 1
    ext a
    obtain ⟨hf, ha⟩ := hc a
    have hh := (h.outside _ _ hf).2.1
    simp only [Attempt.pass, safe, mem_ofPred_eq, hf, ha, hh]
  exact and_congr (and_congr ho hg) (by simp only [mem_ofPred_eq, he])

end TetrominoDeposition.Ordered
