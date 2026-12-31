/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.DecisionBits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma respected_slots (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hout : ∀ i, i ∉ J → L i = K i) (active : Prop) (hJ : J = A ++ D)
    (hr : respects active (D.map (slotRule u r T p J K)) (A.map L).reverse
      (D.map x) (D.map L)) :
    ∀ z ∈ D, (keepMask x z = true → L z = true) ∧
      (active → extraMask x z = true → slotEligible u r T p L z = true → L z = true) := by
  induction D generalizing A with
  | nil => simp
  | cons j D ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,respects] at hr
    obtain ⟨h₁,h₂,h₃⟩ := hr
    rw [h.rule hp hJ hout] at h₂
    have he : J = (A ++ [j]) ++ D := by simp [hJ]
    have h₄ := ih he (by simpa using h₃)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨h₁,fun ha hb hc => h₂ ha hc hb⟩
    · exact h₄ z hz

lemma keep_changes (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) (z : Slot) :
    let M := changedMask δ u r T p J x
    (z ∉ J → M z = keepMask x z) ∧ (keepMask x z = true → M z = true) ∧
    (boxStop δ u r T p J x = 0 → z ∈ J → extraMask x z = true →
      slotEligible u r T p M z = true → M z = true) := by
  intro M
  have he : z ∉ J → M z = keepMask x z := outside_changed δ u r T p x
  refine ⟨he,?_⟩
  by_cases hz : z ∈ J
  · have hr := decision_respects δ u r T p J x
    dsimp only at hr
    rw [← read_changes h.distinct] at hr
    have hm := respected_slots h hp (L:=M)
      (fun _ ha => exterior_changes δ u r T p x ha) _ (A:=[]) (D:=J) rfl hr z hz
    exact ⟨hm.1,fun hs _ => hm.2 (by simpa [boxStop] using hs)⟩
  · exact ⟨(he hz).trans,fun _ hj => (hz hj).elim⟩

end TetrominoDeposition.Cell
