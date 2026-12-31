/-
Le Chen. A3, Chapter 20. Realize the common estimates with square rewards and rate-one
clocks. Grid argument from Shells/Transfers/Proof. Constant marks as in Sh/AnchorLawsProof.
Shared Sh.A3 lemmas.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.PartsTarget
public import TetrominoDeposition.Sh.AnchorCrossings.ClockSupply
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Sh.UprightAddition.Comparison
public import TetrominoDeposition.Sh.UprightAddition.Levels
public import TetrominoDeposition.Sh.UprightAddition.Draw
public import TetrominoDeposition.Cell.CertificateClosure
public import TetrominoDeposition.Shells.LineInput.Closure
public import TetrominoDeposition.Shells.Insertion.Proof
public import TetrominoDeposition.Mix.Frac.ScoreLimit
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

open Shells.Insertion
open Shells.Interior (GridData grid_meas grid_exact grid_law spatial_law)
universe u

def square : A3.Payment where
  points _ := 4
  fixed _ _ _ _ := rfl
  stay _ _ := by norm_num

lemma score_eq (v : ℝ) (p : History) : A3.score square v p = gain v p := by
  have total (l : List Decision) : (l.map square.points).sum = (l.length : ℤ)*4 := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_succ]
      change 4 + _ = _
      ring
  rw [A3.score,A3.Payment.total,total,gain,Anchor.pay,History.duration]
  push_cast
  ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {g : ℝ → ℝ} {S : Scales}

def pair (N : Ω → Counts) : Ω × Ω → AxisZ :=
  let f := Cell.stored N (fun _ => full)
  Prod.map f f

def law (P : Measure Ω) (N : Ω → Counts) : Measure AxisZ :=
  let Q := P.map (Cell.stored N (fun _ => full))
  Q.prod Q

def model (hn : Clocks P N) : A3.Model (Ω × Ω) where
  P := P.prod P
  prob := inferInstance
  f := pair N
  μ := law P N
  probμ := (Crossing.clock_supply hn).1
  pres := by
    have hm := Cell.stored_meas (Mix.plain_clocks hn)
    exact ⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩
  reg := lineInput.{u}.2.2 1 zero_lt_one Ω P N _ (Mix.plain_clocks hn)
  quiet := Interior.quiet_line (Mix.plain_clocks hn)

lemma law_eq {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N' : Ω' → Counts} (hn : Clocks P N) (hn' : Clocks P' N') : law P N = law P' N' := by
  have hi : IdentDistrib N N' P P' :=
    ⟨hn.1.aemeasurable,hn'.1.aemeasurable,Mix.Frac.clock_law hn hn'⟩
  have h := (hi.comp Anchor.axis_meas.snd).map_eq
  exact congrArg₂ Measure.prod h h

lemma speed_nonneg (hn : Clocks P N) (hg : Speed.{u} g) : 0 ≤ g 0 := by
  have h : Inputs (Measure.dirac (10,false)) P N (fun _ _ => (10,false)) := by
    refine ⟨hn,measurable_const,indepFun_const_right _ _,?_,fun _ => ?_⟩
    · obtain ⟨f,hf⟩ := Countable.exists_injective_nat (ℤ × ℕ)
      exact (hn.2.2.1.precomp (Int.ofNat_injective.comp hf)).comp (fun _ _ => (10,false))
        (fun _ => measurable_const)
    · exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)
  rw [← hg Ω P N hn]
  exact div_nonneg (zero_le_one.trans (Cell.speed_bounds h .output _).1) (by norm_num)

lemma rules (hn : Clocks P N) (hg : Speed.{u} g) :
    ∃ read k, A3.Rules (model hn) (g 0) read k := by
  obtain ⟨read,he,ht⟩ := translatedInsertion.{u}
  obtain ⟨hl,k,hk,hf⟩ := ht 1 zero_lt_one Ω P N _ (Mix.plain_clocks hn)
  exact ⟨read,k,he,speed_nonneg hn hg,hl,hk,fun q hq =>
    hf Unit (Common.single q) fun _ => hq⟩

lemma return_gain (h : Crossing.Parts.ConfinedReturn.{u}) (hn : Clocks P N)
    (hg : Speed.{u} g) (hs : S.Physical g) : A3.Gain (law P N) square S (g 0) := by
  obtain ⟨R,p,t₁,_,hp,ht,h⟩ := h g S hg hs Ω P N hn
  refine ⟨R,p,t₁,hp,ht,fun t h₁ a z => ?_⟩
  obtain ⟨E,⟨he,hr⟩,hl,_,hm⟩ := h t h₁ a z
  refine ⟨E,⟨he,fun X hx => (hr X hx).trans ?_⟩,
    fun X Y hx hy e => hl X Y hx hy fun t ht i _ => e t ht i (mem_univ _),hm⟩
  constructor
  · rintro ⟨w,⟨hw,hi,hj⟩,hc,hv⟩
    refine ⟨w,hw,hi,hj,hc,?_⟩
    rw [score_eq,gain]
    rw [Refill.cost,History.duration] at hv
    linarith only [hv]
  · rintro ⟨w,hw,hi,hj,hc,hv⟩
    refine ⟨w,⟨hw,hi,hj⟩,hc,?_⟩
    rw [score_eq,gain] at hv
    rw [Refill.cost,History.duration]
    linarith only [hv]

lemma free_bound (h : FreeTimes.{u}) (hn : Clocks P N)
    (hg : Speed.{u} g) (hs : S.Physical g) : A3.Moment (model hn) square S (g 0) := by
  obtain ⟨τ,c,C,hτ,hc,hC,H⟩ := h g S hg hs Ω P N hn
  refine ⟨τ,c,C,hτ,hc,hC,?_⟩
  filter_upwards [H] with s H a z i j
  obtain ⟨Z,hm,hl,hp,he,hi,hb⟩ := H a z i j
  refine ⟨Z,hm,hl,hp,?_,hi,hb⟩
  filter_upwards [(model hn).reg] with w hw p hq
  rw [score_eq]
  exact (he _ hw.1 hw.2).2 (.inr ⟨p,hq,rfl⟩)

def supply (h : Crossing.Parts.ConfinedReturn.{u}) (h' : FreeTimes.{u})
    (hn : Clocks P N) (hg : Speed.{u} g) (hs : S.Physical g) : A3.Supply (Ω × Ω) where
  toModel := model hn
  pay := square
  cut := fun X hx => (lineInput.{u}.2.1 X hx).1
  v := g
  speed := speed_nonneg hn hg
  S := S
  physical := hs
  clocks := (Crossing.clock_supply hn).2.1
  gain := return_gain h hn hg hs
  free := free_bound h' hn hg hs
  uses := by
    have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
    have H : GridData (P.prod P) (pair N) (law P N) := {
      pres := (model hn).pres
      reg := (model hn).reg.mono fun _ hw => hw.1
      meas := grid_meas
      law := fun hab n J => grid_law hm hab n J
      exactness := fun hab => grid_exact hm hab }
    exact A3.uses square H Cell.certificateComparison (spatial_law hm) (speed_nonneg hn hg)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
