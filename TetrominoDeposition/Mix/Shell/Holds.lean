/-
Le Chen. **L:mix-shell.** Almost surely, after every assignment each field agrees in every
window of a shell with an assigned field that has passed the tests, with the budget U_I. So it
has the bounds of E:mix-57 and E:mix-58, with constants common to all fractions. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.Shell.Windows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (RecordZ AxisZ stored)
open Shells.Variables (Band side sampled sample_law signature representative)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

variable {X} {A : ℝ → ℝ} {t₀ a K qs lam ε C D : ℝ} {p : ℕ} {E : Band → ℕ → ℕ → Set RecordZ}

/-- An assigned field is shown by the representatives that passed the tests. The list that leads to
them is undone first. -/
theorem assigned_shown (g : Grows A t₀ a K) (hD : 1 ≤ D) {w : (S × S) × (S × S)}
    (hs : Sound X A t₀ D (sampled (stored X.N X.B) w))
    (pass : ∀ L i I n k, ageHalf X I (assigned X A t₀ D L i w) ∈ E I n k →
      ShellPassed X A t₀ qs lam ε C p I (Shells.Variables.precision n k)
        (assigned X A t₀ D L i w)) {I : Band}
    (ready : ageRead X I (sampled (stored X.N X.B) w) ∈
      ageReady A t₀ D E I (ticket A t₀ D E I (ageRead X I (sampled (stored X.N X.B) w))))
    (L : List ℕ) (i : Bool) (m : ℕ) :
    Shown X A t₀ qs lam ε C p I
      (reader A t₀ D E I m (ageRead X I (sampled (stored X.N X.B) w)))
      (assigned X A t₀ D L i w) := by
  set z := sampled (stored X.N X.B) w with hz
  obtain ⟨M, hM⟩ := (orbit_read X A t₀ D I _ z).mp ready
  set n := ticket A t₀ D E I (ageRead X I z)
  have back : ageAssign X A t₀ D (M.reverse ++ L) (ageAssign X A t₀ D M z) =
      ageAssign X A t₀ D L z := by rw [assign_append, assign_undo]
  refine ⟨(hs.axis X L i).1, (hs.axis X L i).2 I, fun k => ?_⟩
  set s := signature I k (M.reverse ++ L)
  have join : side i (ageAssign X A t₀ D (representative I k s) (ageAssign X A t₀ D M z)) =
      assigned X A t₀ D (M ++ representative I k s) i w := by
    unfold assigned
    rw [assign_append]
  refine ⟨_, (hs.axis X (M ++ representative I k s) i).1,
    (hs.axis X (M ++ representative I k s) i).2 I, fun q hq => ?_,
    pass (M ++ representative I k s) i I n k ?_⟩
  · have h := agreement (X := X) g.mono (fun s hs => zero_le_one.trans (g.one s hs)) hD I k
      (M.reverse ++ L) (ageAssign X A t₀ D M z) i hq
    rw [back] at h
    exact h.symm.trans (congrArg (fun Y => ageHalf X I Y q) join)
  · have h := hM k s i
    rw [ageAct_eq, side_read, join] at h
    exact h

/-- **L:mix-shell**, from the ratios, E:mix-54 and L:mix-cost. -/
theorem shellSupply : ShellSupply.{v} := by
  intro hs hr hl H
  obtain ⟨t₀, ht, H⟩ := shell_readers H
  obtain ⟨a, ha, grow⟩ := uniform_grows hr
  obtain ⟨K, hK, grow⟩ := grow t₀ ht
  obtain ⟨t₂, price⟩ := uniform_price hs hr hl
  have F1 := windowFactor_one ha ht hK
  refine ⟨t₀, stayPrice t₀ a K, ht, by unfold stayPrice; linarith, fun ε h1 h2 => ?_⟩
  obtain ⟨p, r₀, hp, hr₀, H⟩ := H (ε / 2) (by linarith) (by linarith)
  refine ⟨p, max r₀ t₂, hp, hr₀.trans (le_max_left _ _), fun rs hrs => ?_⟩
  have h3 := (le_max_left _ _).trans hrs
  obtain ⟨C, C', hC, hC', H⟩ := H rs h3
  obtain ⟨c, R, hc, hR, price⟩ := price t₀ rs ht (hr₀.trans h3) ((le_max_right _ _).trans hrs)
  obtain ⟨C₁, hC₁, bound⟩ := window_bounds.{v} p ha ht hK hp hC hc hR h1 h2
  have e1 := Real.add_one_le_exp 1
  refine ⟨C₁, 2 * C' * Real.exp 1, hC₁, by nlinarith, fun S _ X => ⟨(H S X).1, fun A hA => ?_⟩⟩
  intro qs
  refine ⟨((H S X).2 A hA).1, fun lam hlam D hD => ?_⟩
  obtain ⟨E, hE, read, pass⟩ := ((H S X).2 A hA).2 lam hlam D
  refine ⟨_, read, ?_⟩
  have ready := (sample_law X.clocks).quasiMeasurePreserving.ae (pass_ae A t₀ D hE)
  filter_upwards [sound_ae X A t₀ D, pass, ready] with w h4 h5 h6 L i
  refine ⟨(h4.axis X L i).1, fun I => ⟨(h4.axis X L i).2 I, fun m _ => ?_⟩⟩
  exact bound S X A qs lam (grow S X A hA) (price S X A hA lam hlam) I _ _ (read.one_le I m _)
    (assigned_shown (grow S X A hA) hD h4 h5 (h6 I) L i m)

end TetrominoDeposition.Mix.Shell
