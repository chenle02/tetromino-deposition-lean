/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Costs in units of four
cells. Adapted from Shells.Variables.{PathCost, Instant, Stay, Slab}.
-/
module

public import TetrominoDeposition.Sh.UprightShellsTarget
public import TetrominoDeposition.Sh.UprightSlabCostsProofCarry
public import TetrominoDeposition.Shells.Variables.Assemble

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

/-- Argument order for the cost of a restricted or joined history. -/
abbrev History.uprightCost (p : History) (v : ℝ) := Sh.Upright.cost v p

namespace Variables.BarSwap

open Cell (AxisZ)
open Sh.Upright (pay)

variable {X : AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma cost_join (v : ℝ) (h : p.last = q.first) :
    (p.join q).uprightCost v = p.uprightCost v + q.uprightCost v := by
  simp only [History.uprightCost, Sh.Upright.cost, pay, Bar.historyReward, History.duration,
    History.join, List.map_append, List.sum_append, Int.cast_add, h]
  ring

lemma cost_split (hc : Cutting X) (hp : p.Valid X o) (ha : p.On o a) (v : ℝ) :
    p.uprightCost v =
      (p.restrict p.first a).uprightCost v + (p.restrict a p.last).uprightCost v :=
  (congrArg (fun q : History => q.uprightCost v) (hc.2.1 p o hp a ha)).symm.trans (cost_join v rfl)

lemma cut_cost (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hc' : p.On o c)
    (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    (p.restrict a c).uprightCost v =
      (p.restrict a b).uprightCost v + (p.restrict b c).uprightCost v := by
  have hv := cut_valid hc hp ha hc' (hab.trans hbc)
  have h : (p.restrict a c).On o b := ⟨hb.1,hab,hbc⟩
  rw [cost_split hc hv h v]
  change ((p.restrict a c).restrict a b).uprightCost v +
    ((p.restrict a c).restrict b c).uprightCost v = _
  rw [cut_cut hc hp ha hc' le_rfl hab hbc, cut_cut hc hp ha hc' hab hbc le_rfl]

/-- At a single time at most two decisions are possible. A tagged
decision pays between zero and one, and a shift pays zero. -/
lemma instant (hp : p.Valid X o) (ht : time p.first = time p.last) (v : ℝ) :
    |(p.finish:ℝ) - p.start| ≤ 2 ∧ |p.uprightCost v| ≤ 2 := by
  have table (e : Bool) : ∀ j ∈ Graphical.readers (Cell.cell e),
      |Graphical.weight (1,e) 0 j| ≤ 4 := by cases e <;> decide
  have ha (d : Decision) (hd : d ∈ p.steps) : |Bar.actionReward d| ≤ 4 := by
    have h := (hp.2.2.2.2.1 d hd).1
    cases he : d.tag with
    | none => simp [Bar.actionReward, he]
    | some z =>
      rw [Decision.Allowed, he] at h
      rw [Bar.actionReward, he]
      exact table z.2 _ h
  have hs : ∀ L : List Decision, L ⊆ p.steps →
      |(L.map Bar.actionReward).sum| ≤ (L.length:ℤ) * 4 := by
    intro L
    induction L with
    | nil => simp
    | cons d L ih =>
      intro h
      obtain ⟨hd, hL⟩ := List.cons_subset.mp h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans (by linarith [ha d hd, ih hL])
  have hw : |Bar.historyReward p| ≤ 8 :=
    (hs p.steps (by exact fun _ h => h)).trans (by have := instant_length hp ht; omega)
  refine ⟨(Variables.instant hp ht v).1, ?_⟩
  rw [History.uprightCost, Sh.Upright.cost, History.duration, ht, sub_self, mul_zero,
    zero_sub, abs_neg, pay, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4), ← Int.cast_abs]
  exact_mod_cast show |Bar.historyReward p| ≤ 2 * 4 from hw

lemma stay (hx : RegularAxis X) (ha : IsLayer none a) (hb : IsLayer none b)
    (hab : a ≤ b) (i : ℤ) (v : ℝ) :
    ∃ p, Endpoints X none a b i i p ∧ p.uprightCost v ≤ v * (time b - time a) := by
  obtain ⟨p,h,h₁,h₂,h₃⟩ := Sh.Upright.Slab.staying hx ha hb hab i v
  exact ⟨p,⟨h,h₁,h₂⟩,h₃⟩

/-- An ordinary representative is tested only at positive duration. -/
def Slab (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (I : Band) (u : ℝ) (X : AxisZ) : Prop :=
  ∀ a b, IsLayer none a → IsLayer none b →
    left I ≤ time a → time b ≤ right I → time a < time b →
    ∀ x y : ℤ,
      let h := time b - time a
      let z := (y : ℝ) - x
      let A := budget S I u h (min |(x : ℝ)| |(y : ℝ)|)
      (∀ p, Endpoints X none a b x y p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ p.uprightCost v) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none a b x y p ∧
        p.uprightCost v ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

end Variables.BarSwap
end TetrominoDeposition.Shells
