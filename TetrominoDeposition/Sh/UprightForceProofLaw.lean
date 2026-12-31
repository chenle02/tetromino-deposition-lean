/-
Le Chen. T:sh-order, I10f. Axis shifts, reflection and independent links. Adapted from
Shells.GainLaw. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofLinks
public import TetrominoDeposition.Shells.GainLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Diameter (Region ClockLaw)
open GainMove
open GainLaw (Regular stored_law mirror apart_mul)

universe u

variable {a b s s' v r r' : ℝ} {y : ℤ} {I I' : Set ℤ}

/-- The probability that all pairs of I × I' are connected in duration s. -/
def odds (μ : Measure AxisZ) (a s v r : ℝ) (I I' : Set ℤ) : ℝ :=
  μ.real (links_read a s v r I I' univ).choose

lemma odds_reads (a s v r : ℝ) (I I' : Set ℤ) :
    Reads (Links a s v r I I' univ) (links_read a s v r I I' univ).choose :=
  (links_read a s v r I I' univ).choose_spec

/-- Invariance under a shift of time and a shift or reflection of the sites. -/
def Steady (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ (a b s r : ℝ) (e : ℤˣ) (d i j : ℤ),
    odds μ a s v r {i} {j} ≤ odds μ b s v r {siteAt e d i} {siteAt e d j}

lemma odds_le {μ : Measure AxisZ} (h : Regular μ) {c w x : ℝ} {J J' : Set ℤ}
    (hh : ∀ X, RegularAxis X → Links a s v r I I' univ X → Links c w v x J J' univ X) :
    odds μ a s v r I I' ≤ odds μ c w v x J J' :=
  h _ _ (odds_reads _ _ _ _ _ _).1 (odds_reads _ _ _ _ _ _).1 fun X hX hx =>
    ((odds_reads _ _ _ _ _ _).2 X hX).mpr (hh X hX (((odds_reads _ _ _ _ _ _).2 X hX).mp hx))

/-- Consecutive connections through one site. -/
theorem odds_mul {μ : Measure AxisZ} [IsProbabilityMeasure μ] (h : Regular μ) (law : ClockLaw μ)
    (cut : ∀ X, RegularAxis X → Cutting X) (hs : 0 < s) (hs' : 0 < s') :
    odds μ a s v r I {y} * odds μ (a+s) s' v r' {y} I' ≤ odds μ a (s+s') v (r+r') I I' := by
  have h1 := odds_reads a s v r I {y}
  have h2 := odds_reads (a+s) s' v r' {y} I'
  unfold odds
  rw [← apart_mul law hs hs' h1.1 h2.1 (links_local le_rfl le_rfl subset_rfl h1)
    (links_local le_rfl le_rfl subset_rfl h2)]
  refine h _ _ (h1.1.inter h2.1) (odds_reads _ _ _ _ _ _).1 fun X hX hx => ?_
  exact ((odds_reads _ _ _ _ _ _).2 X hX).mpr
    (links_join (cut X hX) ((h1.2 X hX).mp hx.1) ((h2.2 X hX).mp hx.2))

/-- A reflected move still pays 3/4, a stay still pays one. -/
lemma reflected_cost {r : ℝ} {e : ℤˣ} {d : ℤ} {p : History}
    (h : Tagged p) (v : ℝ) : cost v (put r e d p) = cost v p := by
  have he : Bar.historyReward (put r e d p) = Bar.historyReward p := by
    simp only [Bar.historyReward,put,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    obtain ⟨z,hz,hm⟩ := h s hs
    have h' := (move_allowed (e := e) hm).1
    simp only [Function.comp,entryAt,Bar.actionReward,hz,Option.map_some,tagAt]
    rw [Repetition.table _ _ h',Repetition.table _ _ hm]
    simp
  rw [cost,cost,put_duration,pay,pay,he]

lemma links_move {X Y : AxisZ} {e : ℤˣ} {d i j : ℤ}
    (h : ∀ u ∈ Ico 0 s, ∀ z, Launch X (a+u) z ↔ Launch Y (b+u) (tagAt e d z))
    (hx : Links a s v r {i} {j} univ X) :
    Links b s v r {siteAt e d i} {siteAt e d j} univ Y := by
  rintro _ rfl _ rfl
  obtain ⟨p,⟨hp,-⟩,rfl,rfl,h3⟩ := hx _ rfl _ rfl
  refine ⟨_,⟨put_panel h hp,fun _ _ => mem_univ _⟩,rfl,put_finish _ _ _ _,?_⟩
  rwa [reflected_cost (tagged hp.1)]

/-- The law of the clocks is invariant. -/
theorem steady (shift : AxisShift.{u}) {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    (hm : MarkedClocks α P N M) (v : ℝ) :
    Steady ((P.prod P).map (Prod.map (Cell.stored N M) (Cell.stored N M))) v := by
  obtain ⟨C,_,hC,hl⟩ := shift
  intro a b s r e d i j
  -- the shift, for any clocks with this law
  have key : ∀ (N' : Ω → Counts) (M' : Ω → Cell.Bits), MarkedClocks α P N' M' →
      let f := Prod.map (Cell.stored N' M') (Cell.stored N' M')
      ∀ i j d : ℤ, odds ((P.prod P).map f) a s v r {i} {j} ≤
        odds ((P.prod P).map f) b s v r {siteAt 1 d i} {siteAt 1 d j} := by
    intro N' M' hm' f i j d
    have mh := Cell.stored_meas hm'
    have mf : Measurable f := mh.prodMap mh
    have hμ : (P.prod P).map f = (P.map (Cell.stored N' M')).prod (P.map (Cell.stored N' M')) :=
      (Measure.map_prod_map P P mh mh).symm
    obtain ⟨hp,hL⟩ := hl α Ω P N' M' hm' (a-b) (-d)
    rw [← hμ] at hp
    have h1 := odds_reads a s v r {i} {j}
    have h2 := odds_reads b s v r {siteAt 1 d i} {siteAt 1 d j}
    unfold odds
    rw [← hp.measureReal_preimage h2.1.nullMeasurableSet,measureReal_def,measureReal_def,
      Measure.map_apply mf h1.1,Measure.map_apply mf (hp.measurable h2.1)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [AxisShift.quiet_pair hm' 0,hL] with w hw hL hx
    refine (h2.2 _ (hC _ _ _ hw.1).1).mpr (links_move (fun u _ z => ?_) ((h1.2 _ hw.1).mp hx))
    rw [show tagAt 1 d z = (z.1+d,z.2) by simp [tagAt,siteAt]]
    rw [hL]
    rw [show b+u+(a-b) = a+u by ring,add_neg_cancel_right]
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact key N M hm i j d
  -- the reflection
  have hm' := Cell.reflect_inputs hm
  have mh := Cell.stored_meas hm
  have mh' := Cell.stored_meas hm'
  set f := Prod.map (Cell.stored N M) (Cell.stored N M) with hf
  set f' := Prod.map (Cell.stored (Cell.reflectCounts ∘ N) (Cell.reflectBits ∘ M))
    (Cell.stored (Cell.reflectCounts ∘ N) (Cell.reflectBits ∘ M)) with hf'
  have mf : Measurable f := mh.prodMap mh
  have mf' : Measurable f' := mh'.prodMap mh'
  have he : ∀ w, f' w = mirror (f w) := fun w => rfl
  have hlaw : (P.prod P).map f' = (P.prod P).map f := by
    have h1 : P.map (Cell.stored (Cell.reflectCounts ∘ N) (Cell.reflectBits ∘ M)) =
        P.map (Cell.stored N M) := stored_law hm' hm
    rw [hf,hf',← Measure.map_prod_map P P mh mh,← Measure.map_prod_map P P mh' mh',h1]
  have h0 : odds ((P.prod P).map f) a s v r {i} {j} ≤
      odds ((P.prod P).map f') a s v r {siteAt (-1) 0 i} {siteAt (-1) 0 j} := by
    have h1 := odds_reads a s v r {i} {j}
    have h2 := odds_reads a s v r {siteAt (-1) 0 i} {siteAt (-1) 0 j}
    unfold odds
    rw [measureReal_def,measureReal_def,Measure.map_apply mf h1.1,Measure.map_apply mf' h2.1]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [AxisShift.quiet_pair hm 0,AxisShift.quiet_pair hm' 0] with w hw hw' hx
    refine (h2.2 _ hw'.1).mpr (links_move (fun u _ z => ?_) ((h1.2 _ hw.1).mp hx))
    change Launch (f w) (a+u) z ↔ Launch (mirror (f w)) (a+u) (tagAt (-1) 0 z)
    have : ∀ X : AxisZ, ∀ t : ℝ, ∀ z : Cell.Tag,
        Launch (mirror X) t z ↔ Launch X t (-z.1,z.2) := by
      intro X t z
      unfold Launch mirror
      split <;> rfl
    rw [this]
    simp [tagAt,siteAt]
  refine h0.trans ((key _ _ hm' _ _ d).trans_eq ?_)
  rw [← hf',hlaw]
  simp [siteAt]

end TetrominoDeposition.Sh.Upright.Forcing
