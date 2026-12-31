/-
Le Chen. Determining the first high score and a possible starting site from the suffix clocks.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CrossLaw
public import TetrominoDeposition.Ages.FirstOn
public import TetrominoDeposition.Ages.ReadScore

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {Y : Ω → ClockField}
  {e p : ℝ} {G : Finset ℝ}

def hitFrom (X : Diagram Ω) (e w V B : ℝ) (F : Finset ℤ) (p : ℝ) (x : ℤ) : Set Ω :=
  {ω | ∃ y ∈ F, ∃ b, X.HasScore (e-p) p w x y ω b ∧ B < b - p*V}

lemma highAt_reads (hs : X.Sees Y (e-p) p) (hk : X.KernelInput) (hp : p ∈ Icc 0 e)
    (w V B : ℝ) (F : Finset ℤ) : X.Reads Y (X.highAt e w V B F p) := by
  unfold highAt
  refine reads_bex fun y _ => hs.score hk (sub_nonneg.mpr hp.2) hp.1 w y
    (fun b => B < b - p*V) ?_
  exact fun _ _ h h' => h'.trans_le (sub_le_sub h le_rfl)

lemma hitFrom_reads (hs : X.Sees Y (e-p) p) (hk : X.KernelInput) (hp : p ∈ Icc 0 e)
    (w V B : ℝ) (F : Finset ℤ) (x : ℤ) : X.Reads Y (X.hitFrom e w V B F p x) := by
  unfold hitFrom
  exact reads_bex fun y _ => hs.test hk (sub_nonneg.mpr hp.2) hp.1 w x y (fun b => B < b - p*V)

/-- At the cut e-p the future contains every shorter suffix in the grid. -/
lemma firstHigh_reads (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (w V B : ℝ) (F : Finset ℤ) (p : G) :
    X.Reads (X.future (e-p)) (firstOn (fun q : G => X.highAt e w V B F q) p) := by
  refine firstOn_reads p fun q hq => ?_
  have ht := sub_nonneg.mpr (hg p p.property).2
  have hle : e - (p:ℝ) ≤ e - (q:ℝ) := sub_le_sub le_rfl hq
  exact highAt_reads (X.future_sees h hk ht hle q) hk (hg q q.property) w V B F

end TetrominoDeposition.Ages.Diagram
