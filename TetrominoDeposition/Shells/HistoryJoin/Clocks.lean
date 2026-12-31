/-
Le Chen. The clocks seen from any origin, all on one probability space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.HistoryJoin.Read
public import TetrominoDeposition.Ring.Join.Coins
public import TetrominoDeposition.Cell.FilmSpeed
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.PassageAgreement.Clock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.HistoryJoin

open Cell (RecordZ AxisZ)
open Graphical PassageAgreement

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}

lemma store_read {x : RecordZ} {n : Counts} {b : Cell.Bits} (hn : regular n)
    (hx : x = Cell.storeField (Cell.fieldOf n b))
    (hu : ∀ i : ℤ, ∀ k : ℕ, ∃ t : Time, k < count x i t) :
    x = Cell.storeField (Cell.fieldOf (count x) (flag x)) := by
  subst hx
  rw [count_store hn b] at hu ⊢
  rw [flag_store hn hu b]

/-- The second half after a measure preserving change of origin which
keeps regular pairs regular is again made of marked clocks. -/
lemma moved_clocks (hc : MarkedClocks α P N M) {T : AxisZ → AxisZ}
    (hT : let Q := P.map (Cell.stored N M); MeasurePreserving T (Q.prod Q) (Q.prod Q))
    (hr : ∀ X, RegularAxis X → RegularAxis (T X)) :
    let f := Prod.map (Cell.stored N M) (Cell.stored N M)
    let Y := fun w => (T (f w)).2
    MarkedClocks α (P.prod P) (count ∘ Y) (flag ∘ Y) ∧
      ∀ᵐ w ∂P.prod P, regular (count (Y w)) ∧
        T (f w) = axis (count (Y w)) (flag (Y w)) (T (f w)).1 := by
  intro f Y
  have hs := Cell.stored_meas hc
  have hQ : IsProbabilityMeasure (P.map (Cell.stored N M)) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hsp : MeasurePreserving (Cell.stored N M) P (P.map (Cell.stored N M)) := ⟨hs,rfl⟩
  have hY : MeasurePreserving Y (P.prod P) (P.map (Cell.stored N M)) :=
    measurePreserving_snd.comp (hT.comp (hsp.prod hsp))
  have hreg : ∀ᵐ w ∂P.prod P, ∃ (m : Counts) (c : Cell.Bits), regular m ∧
      Y w = Cell.storeField (Cell.fieldOf m c) := by
    filter_upwards [AxisShift.quiet_pair hc 0] with w hw
    obtain ⟨n,m,b,c,_,hm,he⟩ := hr _ hw.1
    exact ⟨m,c,hm,congrArg Prod.snd he⟩
  have hpair : Measurable (fun x : RecordZ => (count x,flag x)) := count_meas.prodMk flag_meas
  have he : IdentDistrib (fun ω => (N ω,M ω)) (fun w => (count (Y w),flag (Y w))) P (P.prod P) := by
    have h₁ : IdentDistrib (Cell.stored N M) Y P (P.prod P) :=
      ⟨hs.aemeasurable,hY.measurable.aemeasurable,hY.map_eq.symm⟩
    have h₂ : (fun ω => (count (Cell.stored N M ω),flag (Cell.stored N M ω))) =ᵐ[P]
        fun ω => (N ω,M ω) := by
      filter_upwards [regular_ae hc.1,unbounded hc.1] with ω hn hu
      exact Prod.ext (count_store hn (M ω)) (flag_store hn hu (M ω))
    exact (IdentDistrib.of_ae_eq (hpair.comp hs).aemeasurable h₂).symm.trans (h₁.comp hpair)
  have hmark : MarkedClocks α (P.prod P) (count ∘ Y) (flag ∘ Y) := by
    refine marked_law hc (count_meas.comp hY.measurable) (flag_meas.comp hY.measurable) ?_ he
    filter_upwards [hreg] with w hw a
    obtain ⟨m,c,hm,hw⟩ := hw
    have : (count ∘ Y) w = m := by rw [comp_apply,hw,count_store hm c]
    rw [this]
    exact ⟨(hm a).1,(hm a).2.1,(hm a).2.2.1⟩
  refine ⟨hmark,?_⟩
  filter_upwards [hreg,unbounded hmark.1] with w hw hu
  obtain ⟨m,c,hm,hw⟩ := hw
  refine ⟨by rw [hw,count_store hm c]; exact hm,Prod.ext rfl ?_⟩
  exact store_read hm hw hu

/-- One clock space serves every origin. A launch at the origin itself
may be lost, so only the times before it are compared. -/
lemma one_space (shift : AxisShift.{u}) (hc : MarkedClocks α P N M) :
    ∃ (Θ : Type u) (_ : MeasurableSpace Θ) (ρ : Measure Θ) (_ : IsProbabilityMeasure ρ)
      (N' : Θ → Counts) (M' : Θ → Cell.Bits), MarkedClocks α ρ N' M' ∧
      Cell.velocity ρ N' (Cell.marks ∘ M') = Cell.velocity P N (Cell.marks ∘ M) ∧
      ∀ a : ℝ, ∃ g : Ω × Ω → Θ, MeasurePreserving g (P.prod P) ρ ∧
        ∀ᵐ w ∂P.prod P, regular (N' (g w)) ∧ ∃ h : RecordZ, ∀ t : ℝ, t ≠ 0 → ∀ z,
          Launch (axis (N' (g w)) (M' (g w)) h) t z ↔
            Launch (Prod.map (Cell.stored N M) (Cell.stored N M) w) (t+a) z := by
  obtain ⟨C,_,hC,hl⟩ := shift
  obtain ⟨ρ,hρ,hm,_⟩ := Cell.Chord.build_model hc
  have hup : MeasurePreserving (ULift.up.{u} : Cell.Chord.Film → _) ρ (ρ.map ULift.up) :=
    ⟨measurable_up,rfl⟩
  have hprob : IsProbabilityMeasure (ρ.map (ULift.up.{u} : Cell.Chord.Film → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr hρ
  have hdown : MeasurePreserving (ULift.down.{u} : _ → Cell.Chord.Film) (ρ.map ULift.up) ρ := by
    refine ⟨measurable_down,?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  have hmu := Ring.Join.pull_marked hm hdown
  refine ⟨ULift.{u} Cell.Chord.Film,inferInstance,ρ.map ULift.up,hprob,
    Cell.Chord.frames ∘ ULift.down,Cell.Chord.flags ∘ ULift.down,hmu,
    (Cell.Chord.velocity_model hmu hm).trans (Cell.Chord.velocity_model hc hm).symm,fun a => ?_⟩
  obtain ⟨h₁,h₂⟩ := moved_clocks hc ((hl α Ω P N M hc a 0).1) (fun X hX => (hC a 0 X hX).1)
  obtain ⟨g,hg,ht⟩ := Cell.Chord.onto_model h₁ hm
  refine ⟨ULift.up ∘ g,hup.comp hg,?_⟩
  filter_upwards [h₂,ht,AxisShift.quiet_pair hc 0] with w hw hw' hq
  have e₁ : Cell.Chord.frames (g w) = _ := congrArg Prod.fst hw'
  have e₂ : Cell.Chord.flags (g w) = _ :=
    congrArg (fun r : Cell.Catalogue => fun p => (r.2 p).2) hw'
  change regular (Cell.Chord.frames (g w)) ∧ ∃ h, ∀ t : ℝ, t ≠ 0 → ∀ z,
    Launch (axis (Cell.Chord.frames (g w)) (Cell.Chord.flags (g w)) h) t z ↔ _
  rw [e₁,e₂]
  refine ⟨hw.1,(C a 0 (Prod.map (Cell.stored N M) (Cell.stored N M) w)).1,fun t h₀ z => ?_⟩
  have hz := (hC a 0 _ hq.1).2 t z.1 z.2
  rw [add_zero] at hz
  refine Iff.trans (iff_of_eq (congrArg (fun X => Launch X t z) hw.2.symm)) (hz.trans ?_)
  exact and_iff_right h₀

end TetrominoDeposition.Shells.HistoryJoin
