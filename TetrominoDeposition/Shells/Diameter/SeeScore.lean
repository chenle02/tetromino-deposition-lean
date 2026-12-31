/-
Le Chen. Quantification over histories and their scores. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Read
public import TetrominoDeposition.Shells.Diameter.Visible
public import TetrominoDeposition.Shells.Diameter.Prices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

/-- Observable quantities of one candidate, before testing validity. -/
structure Observed (Y : Ω → AxisZ) (p : Ω → History) : Prop where
  start : Measurable (fun x => (p x).start)
  finish : Measurable (fun x => (p x).finish)
  reward : Measurable (fun x => ((p x).reward:ℝ))
  site : ∀ c, LayerRead c → Measurable (fun x => (p x).site (c (Y x)))

lemma Visible.path (hY : Measurable Y) {c d : Layer} {E : Ω → History → Prop}
    (h : ∀ p, Observed Y p → Visible Y (fun x => E x (p x))) :
    Visible Y (fun x => ∃ p : History, p.Across (Y x) none c d ∧ E x p) := by
  have H : Visible Y (fun x => ∃ i, Y x ∈ readSet c d i ∧ E x (readHistory c d i (Y x))) := by
    refine Visible.ex fun i => Visible.and (Visible.of_meas ((readSet_meas c d i).preimage hY))
      (h _ ⟨(read_start c d i).comp hY,(read_finish c d i).comp hY,
        (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp ((read_reward c d i).comp hY),
        fun u hu => (read_site c d i hu).comp hY⟩)
  refine H.congr fun x hx => ⟨?_,?_⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,readHistory_valid hx hi,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨i,hi,he⟩

lemma Visible.admits {x y : Ω → ℤ} (i : Fin m) (hx : Measurable x) (hy : Measurable y) :
    Visible Y (fun w => l.admits i (x w) (y w)) := by
  cases l with
  | free => exact of_meas (measurableSet_eq_fun measurable_const hx)
  | pairs => exact of_meas (measurableSet_eq_fun measurable_const (hx.prodMk hy))

lemma Visible.score (hY : Measurable Y) (hr : Measurable r)
    {E : Ω → History → ℝ → Prop}
    (h : ∀ p s, Observed Y p → Measurable s → Visible Y (fun x => E x (p x) (s x))) :
    Visible Y (fun x => ∃ p s, Scores (slab a T (Y x)) (l.price (r x)) p s ∧ E x p s) := by
  have H : Visible Y (fun x => ∃ p : History,
      p.Across (Y x) none (before a) (after (a+T)) ∧
        ∃ i, l.admits i p.start p.finish ∧ E x p (r x i + p.reward)) := by
    refine Visible.path hY fun p hp => Visible.ex fun i =>
      (Visible.admits i hp.start hp.finish).and (h p _ hp ?_)
    exact ((measurable_pi_apply i).comp hr).add hp.reward
  refine H.congr fun x _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,i,hi,he⟩
    exact ⟨p,_,scores_iff.mpr ⟨hp,i,hi,rfl⟩,he⟩
  · rintro ⟨p,s,hp,he⟩
    obtain ⟨h',i,hi,rfl⟩ := scores_iff.mp hp
    exact ⟨p,h',i,hi,he⟩

end TetrominoDeposition.Shells.Diameter
