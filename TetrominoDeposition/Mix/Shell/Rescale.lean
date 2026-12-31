/-
Le Chen. L:mix-nesting, the pieces of a path in the shells. The base divides an interval of
layers at the dyadic ages. A change of the unit of time carries this to the sticky ages. Lower
bounds for the pieces add up along the division. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Splits
public import TetrominoDeposition.Shells.Variables.Divide
import TetrominoDeposition.Shells.Variables.SumLower
import TetrominoDeposition.Shells.Variables.Instant
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (AxisZ)
open Shells (History Layer ZeroOption RegularAxis IsLayer time Cutting)
open Shells.Variables (Band Box Partition Passive toll left right cut_endpoints cut_box cost_split
  on_first on_last at_first instant time_mono leaf_smaller)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The layer at c times the time. -/
def rescale (c : ℝ) (a : Layer) : Layer := toLex (c * time a, (ofLex a).2)

variable {c : ℝ} {a b : Layer} {o : ZeroOption}

lemma time_rescale (c : ℝ) (a : Layer) : time (rescale c a) = c * time a := rfl

lemma rescale_mono (hc : 0 < c) (hab : a ≤ b) : rescale c a ≤ rescale c b := by
  rcases Prod.Lex.le_iff.1 hab with h | ⟨h, h'⟩
  · exact Prod.Lex.le_iff.2 (.inl (mul_lt_mul_of_pos_left h hc))
  · exact Prod.Lex.le_iff.2 (.inr ⟨congrArg (c * ·) h, h'⟩)

lemma rescale_back (hc : c ≠ 0) (a : Layer) : rescale c⁻¹ (rescale c a) = a := by
  have h : c⁻¹ * (c * time a) = time a := by field_simp
  unfold rescale
  exact congrArg (fun t => (toLex (t, (ofLex a).2) : Layer)) h

lemma rescale_layer (c : ℝ) (ha : IsLayer o a) : IsLayer o (rescale c a) := by
  rcases ha with h | h | ⟨h, h'⟩
  · exact .inl (congrArg (rescale c) h)
  · exact .inr (.inl (congrArg (rescale c) h))
  · refine .inr (.inr ⟨h, ?_⟩)
    subst h'
    exact congrArg (fun t => (toLex (t, 1) : Layer)) (mul_zero c)

lemma rescale_passive (hc : 0 < c) (h : Passive a b) : Passive (rescale c a) (rescale c b) := by
  have e0 : rescale c (Shells.before 0) = Shells.before 0 :=
    congrArg (fun t => (toLex (t, 0) : Layer)) (mul_zero c)
  have e2 : rescale c (Shells.after 0) = Shells.after 0 :=
    congrArg (fun t => (toLex (t, 2) : Layer)) (mul_zero c)
  exact h.imp (fun h => e0 ▸ rescale_mono hc h) fun h => e2 ▸ rescale_mono hc h

/-- A lower bound with the error E toll² for each path that stays in one shell, between the ages lo
and hi, of duration at most H and within the distance B. -/
def LeafBound (lam ε E T γ lo hi H B : ℝ) (Y : AxisZ) : Prop :=
  ∀ (I : Band) (l : History), l.Valid Y none → InShell X I l.first l.last →
    lo ≤ X.α * time l.first → X.α * time l.last ≤ hi → ageBetween X l.first l.last ≤ H →
    Box l none B →
      (1 - ε) * costShape X lam (ageBetween X l.first l.last) ((l.finish:ℝ) - l.start) -
        E * toll T γ (ageBetween X l.first l.last) ^ 2 ≤ historyCost X l

variable {X} {lam ε E T γ lo hi H B w : ℝ} {Y : AxisZ}

/-- A path of duration zero, across the option or at one time. -/
lemma point_bound (hl : 0 ≤ lam) (hε : 0 ≤ ε) (h0 : 2 * lam + 2 ≤ E * toll T γ 0 ^ 2)
    {p : History} (hp : p.Valid Y o) (ht : time p.first = time p.last) :
    (1 - ε) * costShape X lam (ageBetween X p.first p.last) ((p.finish:ℝ) - p.start) -
      E * toll T γ 0 ^ 2 ≤ historyCost X p := by
  obtain ⟨h1, h2⟩ := instant hp ht (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0)
  have e : ageBetween X p.first p.last = 0 := by rw [ageBetween, ht, sub_self, mul_zero]
  rw [e, cost_physical]
  have d0 : 0 ≤ X.d := Real.sqrt_nonneg _
  have d1 : X.d ≤ 1 := Real.sqrt_le_one.2 X.α.2.2
  have h3 : costShape X lam 0 ((p.finish:ℝ) - p.start) ≤ 2 * lam := by
    refine shape_le X hl fun q hq => ?_
    rw [zero_mul, sub_zero]
    calc q * ((p.finish:ℝ) - p.start) ≤ |q| * |(p.finish:ℝ) - p.start| :=
          (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ lam * 2 := by gcongr
      _ = _ := mul_comm _ _
  have h4 := shape_nonneg X ((p.finish:ℝ) - p.start) hl le_rfl
  have h5 := mul_nonneg hε h4
  have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 d0
  linarith

/-- **The lower bounds add up** along a division of the interval in sticky ages. -/
theorem sum_pieces (hr : RegularAxis Y) (hl : 0 ≤ lam) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hT : 0 < T)
    (hγ : 0 < γ) (hE : 0 ≤ E) (h0 : 2 * lam + 2 ≤ E * toll T γ 0 ^ 2)
    (low : LeafBound X lam ε E T γ lo hi H B Y) (part : Partition T γ o a b w)
    {p : History} (hp : p.Valid Y o) (ea : p.first = rescale (X.α:ℝ)⁻¹ a)
    (eb : p.last = rescale (X.α:ℝ)⁻¹ b) (la : lo ≤ time a) (lb : time b ≤ hi)
    (hd : time b - time a ≤ H) (hB : Box p o B) :
    (1 - ε) * costShape X lam (ageBetween X p.first p.last) ((p.finish:ℝ) - p.start) -
      E * toll T γ H * w ≤ historyCost X p := by
  have hc : Cutting Y := (Shells.cuttingPlanarity Y hr).1
  have hα := inv_pos.2 X.pos
  have back (t : ℝ) : (X.α:ℝ) * ((X.α:ℝ)⁻¹ * t) = t := by
    have := X.pos.ne'
    field_simp
  have len {d e : Layer} : ageBetween X (rescale (X.α:ℝ)⁻¹ d) (rescale (X.α:ℝ)⁻¹ e) =
      time e - time d := by
    rw [ageBetween, time_rescale, time_rescale, mul_sub, back, back]
  induction part generalizing p with
  | point _ _ _ ht =>
    have hH : 0 ≤ H := by linarith
    refine (sub_le_sub_left (leaf_smaller hγ hT hE hH) _).trans (point_bound hl hε h0 hp ?_)
    rw [ea, eb, time_rescale, time_rescale, ht]
  | @piece a b I _ _ passive lt first last =>
    have e : ageBetween X p.first p.last = time b - time a := by rw [ea, eb, len]
    have pas : Passive p.first p.last := by
      rw [ea, eb]
      exact rescale_passive hα passive
    have h := low I p (pas.change hp none)
      ⟨by rwa [ea, time_rescale, back], by rwa [eb, time_rescale, back], by
        rw [ea, eb, time_rescale, time_rescale]
        exact mul_lt_mul_of_pos_left lt hα⟩
      (by rwa [ea, time_rescale, back]) (by rwa [eb, time_rescale, back]) (by rwa [e]) hB.erase
    rw [e] at h ⊢
    exact (sub_le_sub_left (leaf_smaller hγ hT hE hd) _).trans h
  | @cut a b d u w l r il ir =>
    have hm : p.On o (rescale (X.α:ℝ)⁻¹ b) := ⟨rescale_layer _ l.bounds.2.1,
      ea ▸ rescale_mono hα l.bounds.2.2, eb ▸ rescale_mono hα r.bounds.2.2⟩
    set m := rescale (X.α:ℝ)⁻¹ b with hm'
    have t1 := time_mono l.bounds.2.2
    have t2 := time_mono r.bounds.2.2
    obtain ⟨⟨v1, -, -⟩, -, f1⟩ := cut_endpoints hc hp (on_first hp) hm hm.2.1
    obtain ⟨⟨v2, -, -⟩, -, f2⟩ := cut_endpoints hc hp hm (on_last hp) hm.2.2
    have ls := il v1 ea rfl la (t2.trans lb) (by linarith)
      (cut_box hc hp (on_first hp) hm hB)
    have rs := ir v2 rfl eb (la.trans t1) lb (by linarith) (cut_box hc hp hm (on_last hp) hB)
    rw [f1] at ls
    rw [f2] at rs
    change (1 - ε) * costShape X lam (ageBetween X p.first m)
      ((p.site m:ℝ) - (p.site p.first:ℤ)) - _ ≤ _ at ls
    change (1 - ε) * costShape X lam (ageBetween X m p.last)
      ((p.site p.last:ℝ) - (p.site m:ℤ)) - _ ≤ _ at rs
    rw [at_first hp] at ls
    have split : historyCost X p =
        historyCost X (p.restrict p.first m) + historyCost X (p.restrict m p.last) := by
      rw [cost_physical, cost_physical, cost_physical, cost_split hc hp hm, mul_add]
    have g1 : 0 ≤ ageBetween X p.first m :=
      mul_nonneg X.pos.le (sub_nonneg.2 (time_mono hm.2.1))
    have g2 : 0 ≤ ageBetween X m p.last :=
      mul_nonneg X.pos.le (sub_nonneg.2 (time_mono hm.2.2))
    have add := shape_add X (x := (p.site m:ℝ) - p.start) (y := (p.site p.last:ℝ) - p.site m)
      hl g1 g2
    rw [show ageBetween X p.first m + ageBetween X m p.last = ageBetween X p.first p.last by
        unfold ageBetween; ring,
      show (p.site m:ℝ) - p.start + ((p.site p.last:ℝ) - p.site m) = p.finish - p.start by
        rw [Shells.History.finish]; ring] at add
    have := mul_le_mul_of_nonneg_left add (sub_nonneg.2 hε')
    rw [split]
    linarith

end TetrominoDeposition.Mix.Shell
