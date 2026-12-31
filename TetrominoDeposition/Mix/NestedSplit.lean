/-
Le Chen. L:mix-a49, the bounds of E:mix-59 at one scale read on the pieces of one path: the
cost of a piece from below, the range of the path from its cost and one visit, and its cost
from above. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NestedPowersTarget
public import TetrominoDeposition.Shells.Variables.Enclosure
public import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Nested

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Variables

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {Y : AxisZ} {o : ZeroOption} {p : History}
  {a b c d e : Layer} {A qs lam ε M f γ W T r v N K : ℝ} {k : ℕ}

/-- The sticky cost is √α times the cost of the history at the speed of the free score. -/
lemma raw_cost (X : Diagram S) (p : History) :
    historyCost X p = X.d * p.cost (rawSpeed X) := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have ha : (X.α:ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  simp only [historyCost, pathCost, ageBetween, rawSpeed, Diagram.speed, zero_div, History.cost,
    History.duration]
  generalize X.drift = r
  rw [ha]
  field_simp
  ring

lemma age_nonneg (h : a ≤ b) : 0 ≤ ageBetween X a b :=
  mul_nonneg X.pos.le (sub_nonneg.2 (time_mono h))

lemma age_add (a b c : Layer) : ageBetween X a c = ageBetween X a b + ageBetween X b c := by
  unfold ageBetween; ring

lemma cost_parts (hc : Cutting Y) (hp : p.Valid Y o) (ha : p.On o a) (hd : p.On o d)
    (he : p.On o e) (hb : p.On o b) (h₁ : a ≤ d) (h₂ : d ≤ e) (h₃ : e ≤ b) :
    historyCost X (p.restrict a b) = historyCost X (p.restrict a d) +
      historyCost X (p.restrict d e) + historyCost X (p.restrict e b) := by
  simp only [raw_cost]
  rw [cut_cost hc hp ha he hb (h₁.trans h₂) h₃, cut_cost hc hp ha hd he h₁ h₂]
  ring

lemma window_sub (h : InWindow X W T r a b) (h₁ : a ≤ d) (h₃ : e ≤ b) :
    InWindow X W T r d e := by
  have hα := X.pos.le
  obtain ⟨g₁, g₂, g₃⟩ := h
  have k₁ := mul_le_mul_of_nonneg_left (time_mono h₁) hα
  have k₂ := mul_le_mul_of_nonneg_left (time_mono h₃) hα
  refine ⟨g₁.trans k₁, k₂.trans g₂, le_trans ?_ g₃⟩
  unfold ageBetween
  linarith [mul_sub (X.α:ℝ) (time e) (time d), mul_sub (X.α:ℝ) (time b) (time a)]

/-- The last factor of E:mix-59 is at most 1 on pieces no longer than T. -/
lemma toll_le (hT : 1 ≤ T) (hγ : 0 < γ) {h : ℝ} (hh : h ≤ T) : (max h 1 / T) ^ γ ≤ 1 :=
  Real.rpow_le_one (by positivity) ((div_le_one (by linarith)).2 (max_le hh hT)) hγ.le

/-- **The cost of a piece from below.** All sites of the path between a and b are within
(ρ - 1) A². -/
lemma piece_low (nb : NestedBound X A qs lam ε M f γ W T r v N k Y) (hc : Cutting Y) (hT : 1 ≤ T)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hA : 0 < A) (hv : 0 ≤ v) (hp : p.Valid Y o) (hd : p.On o d)
    (he : p.On o e) (hw : InWindow X W T r a b) (hab : ageBetween X a b ≤ T) (h₁ : a ≤ d)
    (h₂ : d ≤ e) (h₃ : e ≤ b) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hsites : ∀ z, p.On o z → a ≤ z → z ≤ b → |(p.site z:ℝ)| ≤ (ρ - 1) * A ^ 2) :
    (1 - ε) * costShape X lam (ageBetween X d e) ((p.site e:ℝ) - p.site d) -
      M * A * (v + Real.log (2 + ρ)) ^ k ≤ historyCost X (p.restrict d e) := by
  have hwin := window_sub hw h₁ h₃
  have hle : ageBetween X d e ≤ T := by
    have e₁ := age_add (X := X) a d b
    have e₂ := age_add (X := X) d e b
    linarith [age_nonneg (X := X) h₁, age_nonneg (X := X) h₃]
  have hconf : (p.restrict d e).Confined o {i | |(i:ℝ)| ≤ (ρ - 1) * A ^ 2} := fun z hz => by
    have hz' : z ∈ Icc d e := hz.2
    change |((p.restrict d e).site z:ℝ)| ≤ _
    rw [cut_site hc hp hd he hz']
    exact hsites z ⟨hz.1, hd.2.1.trans hz'.1, hz'.2.trans he.2.2⟩ (h₁.trans hz'.1)
      (hz'.2.trans h₃)
  have h := nb.lower o (p.restrict d e) (cut_valid hc hp hd he h₂) hwin ρ hρ hconf
  have ef : (p.restrict d e).finish = p.site e := cut_site hc hp hd he ⟨h₂, le_rfl⟩
  rw [ef] at h
  refine le_trans (sub_le_sub_left ?_ _) h
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hM hA.le) (pow_nonneg
    (add_nonneg hv (Real.log_nonneg (by linarith))) k)) (toll_le hT hγ hle)

/-- **The range.** One visit near zero and a cost of at most q A bound every site. -/
lemma range_le (nb : NestedBound X A qs lam ε M f γ W T r v N k Y) (hc : Cutting Y) (hT : 1 ≤ T)
    (hγ : 0 < γ) (hM : 1 ≤ M) (hf : 0 < f) (hA : 0 < A) (hv : 0 ≤ v) (hp : p.Valid Y o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) (hw : InWindow X W T r a b)
    (hlen : ageBetween X a b ≤ T) {q w : ℝ} (hq : 0 ≤ q)
    (hcost : historyCost X (p.restrict a b) ≤ q * A) (hd : p.On o d) (h₁ : a ≤ d) (h₂ : d ≤ b)
    (hvisit : |(p.site d:ℝ)| ≤ w) (he : p.On o e) (h₃ : a ≤ e) (h₄ : e ≤ b) :
    1 + |(p.site e:ℝ)| / A ^ 2 ≤ M * (1 + w / A ^ 2) + (q + M * v ^ k) / f := by
  have hw0 : 0 ≤ w := (abs_nonneg _).trans hvisit
  have hrest : 0 ≤ (q + M * v ^ k) / f := by positivity
  have hmain : 0 ≤ M * (1 + w / A ^ 2) := by positivity
  rcases le_or_gt (1 + |(p.site e:ℝ)| / A ^ 2) (M * (1 + w / A ^ 2)) with h | h
  · linarith
  have sd : (p.restrict a b).site d = p.site d := cut_site hc hp ha hb ⟨h₁, h₂⟩
  have se : (p.restrict a b).site e = p.site e := cut_site hc hp ha hb ⟨h₃, h₄⟩
  have h5 := nb.far o (p.restrict a b) (cut_valid hc hp ha hb hab) hw d e ⟨hd.1, h₁, h₂⟩
    ⟨he.1, h₃, h₄⟩
  rw [sd, se] at h5
  have h6 : M * (1 + |(p.site d:ℝ)| / A ^ 2) < 1 + |(p.site e:ℝ)| / A ^ 2 :=
    lt_of_le_of_lt (by gcongr) h
  have h7 := h5 h6
  have h8 : historyCost X (p.restrict a b) / A ≤ q := (div_le_iff₀ hA).2 hcost
  have h9 : M * v ^ k * (max (ageBetween X a b) 1 / T) ^ γ ≤ M * v ^ k :=
    mul_le_of_le_one_right (by positivity) (toll_le hT hγ hlen)
  have h10 : 1 + |(p.site e:ℝ)| / A ^ 2 ≤ (q + M * v ^ k) / f := by
    rw [le_div_iff₀' hf]
    exact le_of_sub_nonneg (by
      have : f * (1 + |(p.site e:ℝ)| / A ^ 2) -
        M * v ^ k * (max (ageBetween X a b) 1 / T) ^ γ ≤ q := h7.trans h8
      linarith)
  linarith

/-- An ordinary replacement ends at the same times. -/
lemma time_ordinary (a : Layer) : time (Variables.ordinary a) = time a := by
  unfold Variables.ordinary
  split
  · next h => rw [h]; rfl
  · rfl

lemma ordinary_layer (h : IsLayer o a) : IsLayer none (Variables.ordinary a) := by
  unfold Variables.ordinary
  split
  · exact .inl rfl
  · next h' =>
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h.2 h'

/-- **The cost from above**, for a path that costs at most A more than any replacement. -/
lemma cost_cap (nb : NestedBound X A qs lam ε M f γ W T r v N k Y) (hW : 1 ≤ W) (hT : 0 ≤ T)
    {plain : Bool} (ha : IsLayer o a) (hb : IsLayer o b) (hw : InWindow X W T r a b)
    (hlen : ageBetween X a b = T) {x y : ℤ} (hx : |(x:ℝ)| ≤ N) (hy : |(y:ℝ)| ≤ N)
    (hz : |(y:ℝ) - x| ≤ qs * T / 2) {C : ℝ}
    (hleast : ∀ q, Replaces Y plain o a b x y q → C ≤ historyCost X q + A) :
    C ≤ (1 + ε) * costShape X lam T ((y:ℝ) - x) +
      M * A * (v + Real.log (2 + (1 + max |(x:ℝ)| |(y:ℝ)| / A ^ 2))) ^ k + A := by
  have hTW : T / W ≤ T := div_le_self hT hW
  cases plain with
  | false =>
    obtain ⟨q, hq, hq'⟩ := nb.upper o a b ha hb hw (by rw [hlen]; exact hTW) x y hx hy
      (by rw [hlen]; exact hz)
    rw [hlen] at hq'
    linarith [hleast q (by simpa [Replaces] using hq)]
  | true =>
    have e : ageBetween X (Variables.ordinary a) (Variables.ordinary b) = T := by
      rw [← hlen]; unfold ageBetween; rw [time_ordinary, time_ordinary]
    have hw' : InWindow X W T r (Variables.ordinary a) (Variables.ordinary b) := by
      obtain ⟨g₁, g₂, g₃⟩ := hw
      rw [hlen] at g₃
      exact ⟨by rw [time_ordinary]; exact g₁, by rw [time_ordinary]; exact g₂, by rwa [e]⟩
    obtain ⟨q, hq, hq'⟩ := nb.upper none _ _ (ordinary_layer ha) (ordinary_layer hb) hw'
      (by rw [e]; exact hTW) x y hx hy (by rw [e]; exact hz)
    rw [e] at hq'
    linarith [hleast q (by simpa [Replaces] using hq)]

end TetrominoDeposition.Mix.Nested
