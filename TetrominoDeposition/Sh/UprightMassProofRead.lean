/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Read both normalized charges and every
positive cap at one physical horizon. Uses the power-of-two representation in Bar.PriceAt.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassTarget
public import TetrominoDeposition.Sh.Gradients.Readout
public import TetrominoDeposition.Bar.BarIdentities
public import TetrominoDeposition.Exchange.TimesCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

open Bar (edgeMarks)
open Exchange (Sample)

lemma x_nonneg (d : Data) (m : Counts) (o : Cut) : 0 ≤ (d.atCut m o).data.X o.2 :=
  integral_nonneg fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma y_nonneg (d : Data) (m : Counts) (o : Cut) : 0 ≤ (d.atCut m o).Y := by
  unfold Witness.Datum.Y Bar.meetCount
  split_ifs <;> norm_num

lemma weight_nonneg (d : Data) (m : Counts) (o : Cut) : 0 ≤ d.weight m o :=
  add_nonneg (x_nonneg d m o) (y_nonneg d m o)

lemma mass_nonneg (d : Data) (m : Counts) (U : Set Cut) : 0 ≤ d.mass m U :=
  integral_nonneg (weight_nonneg d m)

lemma mass_mono (hi : Integrable (d.weight m) (cuts 1 d.H)) (U : Set Cut) :
    d.mass m U ≤ d.mass m univ := by
  rw [Data.mass, Data.mass, Measure.restrict_univ]
  exact setIntegral_le_integral hi (.of_forall (weight_nonneg d m))

def charge (s : Sample Ω) (ω : Ω) (o : Cut) := s.price o ω / 16 + s.meeting o ω
def debit (s : Sample Ω) (L : ℝ) (ω : Ω) (o : Cut) :=
  s.price o ω / 16 - s.capped (4*L) o ω / 16

def Reads (s : Sample Ω) (d : Data) (m : Counts) (ω : Ω) : Prop :=
  good m ∧ s.reach ω + s.steps ω = d.portSize m ∧
  ∀ᵐ o ∂cuts 1 d.H, (d.atCut m o).Quiet ∧
    s.reach ω = (d.atCut m o).reach ∧ s.steps ω = (d.atCut m o).depth ∧
    d.weight m o = charge s ω o ∧ ∀ L, 0 < L → d.removed m L o = debit s L ω o

/-- The sample is only used to read fields. Its size is two and its
real horizon is exactly H. No asymptotic estimate is applied at size two. -/
lemma read (U : PriceUnits) (hN : Clocks P N) (hd : d.Allowed S C₀ c₀) :
    ∃ s : Sample Ω, s.Regular ∧ ∀ᵐ ω ∂P, Reads s d (N ω) ω := by
  have ht : 0 < (d.H : ℝ) := zero_lt_one.trans_le (hd.1.trans hd.2.1)
  let z := Real.log d.H / Real.log 2 - 1
  have he : ((2 : ℕ) : ℝ) ^ (1 + z) = d.H := by
    unfold z
    rw [add_sub_cancel, Nat.cast_ofNat, Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log ht]
  obtain ⟨G,hG⟩ := Bar.exists_goodSet hN z
  let s := (Bar.barFamily N (fun _ => 0) z 0 G).sample 2 (uprightOffers d.list)
  have hr : s.Regular := Bar.barRegular (Bar.cutScoresMeas Bar.scoresMeas)
    (Bar.familyPrice Bar.scoresMeas) Bar.familyMeas Ω P N _ z _ G hN hG 2 _
  refine ⟨s,hr,?_⟩
  filter_upwards [hG.2.1] with ω hw
  have hm := hG.2.2.1 ω hw
  refine ⟨hm,?_,?_⟩
  · simp only [s, Bar.barFamily, he, Real.toNNReal_coe, ite_eq_left hw, Data.portSize]
  filter_upwards [Exchange.Weights.cut_ae hm 1 d.H] with o ho
  have hq : (d.atCut (N ω) o).Quiet :=
    ⟨hm,⟨ho.1,ho.2.1⟩,fun i => (hd.2.2.2.2.2 i).1,ho.2.2⟩
  have hh := (U _ hm _ _ (Witness.cut_range hq).2.le d.list o).2.2
  refine ⟨hq,?_,?_,?_,?_⟩ <;>
    simp only [s,Bar.barFamily,he,Real.toNNReal_coe,ite_eq_left hw,charge,debit]
  · rfl
  · rfl
  · exact congrArg (· + (d.atCut (N ω) o).Y) hh.1.symm
  · exact fun L hL => congrArg₂ (· - ·) hh.1.symm (hh.2 L hL).symm

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
