/-
Le Chen. X08, for unit M2. The exchange of clocks in a box, lifted to films. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFilmSwapTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Cell.Chord (Film frames flags tape tape_meas filmSpace)
open Graphical (regular_ae)
open Shells (RegularAxis)

/-- The exchange keeps two systems regular, with no common ring. -/
lemma swap_safe (lo hi : ℝ) (F : Set ℤ) {w : AxisZ × AxisZ} (h : Safe w.1 w.2) :
    Safe (swapBox lo hi F w).1 (swapBox lo hi F w).2 :=
  ⟨(Shells.Selected.safe_chain h.1 (boxCuts lo hi F)).1,
    (Shells.Selected.safe_chain h.2 (boxCuts (-hi) (-lo) F)).1⟩

/-- Laws on two pairs of films are determined by the four tapes. -/
lemma four_tapes_inj {μ ν : Measure ((Film × Film) × (Film × Film))}
    (he : μ.map (Prod.map (Prod.map tape tape) (Prod.map tape tape)) =
      ν.map (Prod.map (Prod.map tape tape) (Prod.map tape tape))) : μ = ν := by
  have h2 := tape_meas.prodMap tape_meas
  have hm := h2.prodMap h2
  have e2 : (Prod.instMeasurableSpace : MeasurableSpace (Film × Film)) ≤
      MeasurableSpace.comap (Prod.map tape tape) Prod.instMeasurableSpace := by
    refine sup_le ?_ ?_
    · rintro A ⟨A',⟨D,hD,rfl⟩,rfl⟩
      exact ⟨Prod.fst ⁻¹' D,measurable_fst hD,rfl⟩
    · rintro A ⟨A',⟨D,hD,rfl⟩,rfl⟩
      exact ⟨Prod.snd ⁻¹' D,measurable_snd hD,rfl⟩
  ext E hE
  have hc : (Prod.instMeasurableSpace : MeasurableSpace ((Film × Film) × (Film × Film))) ≤
      MeasurableSpace.comap (Prod.map (Prod.map tape tape) (Prod.map tape tape))
        Prod.instMeasurableSpace := by
    refine sup_le ?_ ?_
    · rintro A ⟨A',hA,rfl⟩
      obtain ⟨D,hD,rfl⟩ := e2 A' hA
      exact ⟨Prod.fst ⁻¹' D,measurable_fst hD,rfl⟩
    · rintro A ⟨A',hA,rfl⟩
      obtain ⟨D,hD,rfl⟩ := e2 A' hA
      exact ⟨Prod.snd ⁻¹' D,measurable_snd hD,rfl⟩
  replace hE := hc E hE
  obtain ⟨D,hD,rfl⟩ := hE
  rw [← Measure.map_apply hm hD,he,Measure.map_apply hm hD]

/-- X08, for M2. -/
theorem filmSwapSupply : FilmSwapSupply := by
  intro α ρ _ hρ lo hi F M
  have hh : Measurable half := Cell.stored_meas hρ
  have hh2 := hh.prodMap hh
  have hx : Measurable axes := hh2.prodMap hh2
  have r2 := readTape_meas.prodMap readTape_meas
  have hrr := r2.prodMap r2
  have t2 := tape_meas.prodMap tape_meas
  have hC := swapBox_law hρ lo hi F
  -- the tapes of the exchanged systems are regular
  have hreg : ∀ᵐ w ∂M, RegularAxis (swapBox lo hi F (axes w)).1 ∧
      RegularAxis (swapBox lo hi F (axes w)).2 := by
    filter_upwards [safe_ae hρ] with w hw
    have h := swap_safe lo hi F (w := axes w) hw
    exact ⟨h.left,h.right⟩
  have mem {x : AxisZ} (h : RegularAxis x) :
      readTape x.1 ∈ filmSpace ∧ readTape x.2 ∈ filmSpace := by
    obtain ⟨n,m,b,c,hn,hm,rfl⟩ := h
    exact ⟨readTape_mem hn b,readTape_mem hm c⟩
  have hg := hC.measurable.comp hx
  obtain ⟨u₁,m₁,e₁⟩ := lift_tape (readTape_meas.comp hg.fst.fst)
    (hreg.mono fun _ h => (mem h.1).1)
  obtain ⟨u₂,m₂,e₂⟩ := lift_tape (readTape_meas.comp hg.fst.snd)
    (hreg.mono fun _ h => (mem h.1).2)
  obtain ⟨u₃,m₃,e₃⟩ := lift_tape (readTape_meas.comp hg.snd.fst)
    (hreg.mono fun _ h => (mem h.2).1)
  obtain ⟨u₄,m₄,e₄⟩ := lift_tape (readTape_meas.comp hg.snd.snd)
    (hreg.mono fun _ h => (mem h.2).2)
  have hu := (m₁.prodMk m₂).prodMk (m₃.prodMk m₄)
  refine ⟨fun w => ((u₁ w,u₂ w),(u₃ w,u₄ w)),⟨hu,four_tapes_inj ?_⟩,?_⟩
  · let Q := ρ.map (Cell.stored frames flags)
    have hq : MeasurePreserving axes M ((Q.prod Q).prod (Q.prod Q)) :=
      (sample_law hρ).prod (sample_law hρ)
    have h1 : Prod.map (Prod.map tape tape) (Prod.map tape tape) ∘
        (fun w => ((u₁ w,u₂ w),(u₃ w,u₄ w))) =ᵐ[M]
        Prod.map (Prod.map readTape readTape) (Prod.map readTape readTape) ∘
          swapBox lo hi F ∘ axes := by
      filter_upwards [e₁,e₂,e₃,e₄] with w h1 h2 h3 h4
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
    have two : ∀ᵐ w ∂ρ.prod ρ, Prod.map readTape readTape (Prod.map half half w) =
        Prod.map tape tape w := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (readTape_half hρ),
        Measure.quasiMeasurePreserving_snd.ae (readTape_half hρ)] with w h1 h2
      exact Prod.ext h1 h2
    have h2 : Prod.map (Prod.map readTape readTape) (Prod.map readTape readTape) ∘ axes =ᵐ[M]
        Prod.map (Prod.map tape tape) (Prod.map tape tape) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae two,
        Measure.quasiMeasurePreserving_snd.ae two] with w h1 h2
      exact Prod.ext h1 h2
    rw [Measure.map_map (t2.prodMap t2) hu,Measure.map_congr h1,
      ← Measure.map_map hrr hg,(hC.comp hq).map_eq,← hq.map_eq,
      Measure.map_map hrr hx,Measure.map_congr h2]
  · filter_upwards [hreg,e₁,e₂,e₃,e₄] with w hw h1 h2 h3 h4
    have back {x : AxisZ} (h : RegularAxis x) {f g : Film} (hf : tape f = readTape x.1)
        (hg : tape g = readTape x.2) : (half f,half g) = x := by
      obtain ⟨n,m,b,c,hn,hm,rfl⟩ := h
      exact Prod.ext (half_of_tape hn b hf) (half_of_tape hm c hg)
    exact Prod.ext (back hw.1 h1 h2) (back hw.2 h3 h4)

end TetrominoDeposition.Exchange
