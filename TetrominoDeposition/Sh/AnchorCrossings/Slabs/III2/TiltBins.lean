/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofTiltBins.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Cut
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Compact
public import TetrominoDeposition.Shells.Tilted.TiltBins

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter

/-- Some path of one interval from the bin [z,z+U) has (s d + l|d| - cost)/b above u. -/
def Over (w s l b U a t z u : ℝ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a t X p ∧ (p.start:ℝ) ∈ Ico z (z+U) ∧
    u < (s*p.displacement + l*|(p.displacement:ℝ)| - III2.cost w p)/b

theorem over_reader (w s l b U a t z u : ℝ) : ∃ A, Reads (Over w s l b U a t z u) A := by
  have H : Visible (id : AxisZ → AxisZ) (fun X => ∃ p : History,
      p.Across (id X) none (before a) (before (a+t)) ∧ ((p.start:ℝ) ∈ Ico z (z+U) ∧
        u < (s*((p.finish:ℝ)-p.start) + l*|(p.finish:ℝ)-p.start| - (w*t-III2.pay p))/b)) := by
    refine visible_path fun p hp => Visible.of_meas ?_
    have hs : Measurable (fun X => ((p X).start:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp hp.start
    have hf : Measurable (fun X => ((p X).finish:ℝ)) :=
      (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp hp.finish
    have hd : Measurable (fun X => |((p X).finish:ℝ) - (p X).start|) :=
      continuous_abs.measurable.comp (hf.sub hs)
    exact (hs measurableSet_Ico).inter (measurableSet_lt measurable_const
      (((((hf.sub hs).const_mul s).add (hd.const_mul l)).sub
        (measurable_const.sub hp.reward)).div_const _))
  obtain ⟨A,hA,h⟩ := H
  refine ⟨A,hA,fun X hX => (h X hX).trans ?_⟩
  refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => ?_
  have hd : p.duration = t := panel_duration hp
  simp only [History.displacement,III2.cost,hd,Int.cast_sub]

lemma over_move (_H : PanelShift) {X Y : AxisZ} {a a₂ t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r ∈ Ico 0 t, ∀ z, Launch X (a+r) z ↔ Launch Y (a₂+r) z) {w s l b U z u : ℝ}
    (hX : Over w s l b U a t z u X) : Over w s l b U a₂ t z u Y := by
  obtain ⟨p,hp,hz,hu⟩ := hX
  obtain ⟨q,hq,hs,hf,-,hr,hd⟩ := paid_shift X Y a a₂ t ht h p hp
  refine ⟨q,hq,by rwa [hs],?_⟩
  simpa only [History.displacement,III2.cost,hs,hf,hr,hd] using hu

lemma over_iff (H : PanelShift) {X Y : AxisZ} {a a₂ t : ℝ} (ht : 0 ≤ t)
    (h : ∀ r ∈ Ico 0 t, ∀ z, Launch X (a+r) z ↔ Launch Y (a₂+r) z) {w s l b U z u : ℝ} :
    Over w s l b U a t z u X ↔ Over w s l b U a₂ t z u Y :=
  ⟨over_move H ht h,over_move H ht fun r hr z => (h r hr z).symm⟩

/-- Every bin and every place on the axis has a local variable above its scores, with
exponential moment at most G at the parameter A. -/
def TiltBins {Ω : Type*} [MeasurableSpace Ω] (A G w s l b U t : ℝ) (P : Measure Ω)
    (f : Ω → AxisZ) : Prop :=
  ∀ a z : ℝ, ∃ Z : AxisZ → ℝ, Measurable Z ∧ (Region.mk a (a+t) univ).Local Z ∧
    Integrable (fun X => Real.exp (A*Z X)) (P.map f) ∧
    (∫ X, Real.exp (A*Z X) ∂P.map f) ≤ G ∧
    ∀ᵐ ω ∂P, ∀ p : History, Diameter.panel a t (f ω) p → (p.start:ℝ) ∈ Ico z (z+U) →
      (s*p.displacement + l*|(p.displacement:ℝ)| - III2.cost w p)/b ≤ Z (f ω)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ}

lemma tiltBins_of_tail (hf : Measurable f) (hr : ∀ᵐ ω ∂P, RegularAxis (f ω))
    {A K b₀ δ C w s l b U t : ℝ} (hA : 0 < A) (hC : 0 < C) (ht : 0 ≤ t)
    (h₀ : ∀ a z : ℝ, P.real {ω | Over w s l b U a t z b₀ (f ω)} ≤ δ)
    (h₁ : ∀ a z : ℝ, ∀ n : ℕ, P.real {ω | Over w s l b U a t z (K+(n+1)) (f ω)} ≤
      C*Real.exp (-(2*A*(n+1)))) :
    TiltBins A (Real.exp (A*b₀) + Real.exp (A*(K+1))*(δ+C*(1-Real.exp (-A))⁻¹)) w s l b U t P f := by
  intro a z
  obtain ⟨E,hE⟩ := over_reader w s l b U a t z b₀
  choose T hT using fun n : ℕ => over_reader w s l b U a t z (K+(n+1))
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hread : ∀ {F : AxisZ → Prop} {D : Set AxisZ}, Reads F D →
      (P.map f).real D = P.real {ω | F (f ω)} := fun {F D} hD => by
    rw [map_measureReal_apply hf hD.1]
    refine measureReal_congr ?_
    filter_upwards [hr] with ω hω using hD.2 _ hω
  obtain ⟨hi,hb,hae⟩ := two_level (μ := P.map f) hE.1 (fun n => (hT n).1) (K := K) (b₀ := b₀)
    hA hC ((hread hE).trans_le (h₀ a z)) (fun n => (hread (hT n)).trans_le (h₁ a z n))
  refine ⟨twoLevel A K b₀ E T,twoLevel_meas _ _ _ hE.1 fun n => (hT n).1,?_,hi,hb,?_⟩
  · intro X Y hX hY hXY
    have h : ∀ u, Over w s l b U a t z u X ↔ Over w s l b U a t z u Y := fun u =>
      over_iff panelShift ht fun r hr z =>
        hXY (a+r) ⟨by linarith [hr.1],by linarith [hr.2]⟩ z (mem_univ _)
    exact twoLevel_congr _ _ _ ((hE.2 X hX).trans ((h _).trans (hE.2 Y hY).symm))
      fun n => ((hT n).2 X hX).trans ((h _).trans ((hT n).2 Y hY).symm)
  · filter_upwards [ae_of_ae_map hf.aemeasurable hae,hr] with ω hω hreg p hp hz
    exact hω _ (fun h => (hE.2 _ hreg).mpr ⟨p,hp,hz,h⟩)
      fun n hn => ((hT n).2 _ hreg).mpr ⟨p,hp,hz,hn⟩

lemma cut_displacement {X : AxisZ} (h : Cutting X) {a t : ℝ} {m : ℕ} {q : History} (ht : 0 < t)
    (hm : 0 < m) (hq : Diameter.panel a (m*t) X q) :
    (∑ j ∈ Finset.range m, ((splicePanel q a t j).displacement:ℝ)) = q.displacement := by
  obtain ⟨-,h₂,-⟩ := Interior.twin_panel_sum h ht hq 0
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hw : q.Within (before a) (before (a+(n.succ:ℕ)*t)) := by
    rw [← hq.2.1,← hq.2.2]
    exact ⟨le_rfl,hq.1.2.2.1,le_rfl⟩
  have he : (splicePanel q a t n).finish = q.finish := by
    rw [splicePanel_end h hq.1 ht.le hw (Nat.lt_succ_self n),History.finish,hq.2.2]
  have hs := sum_displacement (p := splicePanel q a t) (m := n) h₂
  rw [he,Interior.twin_panel_zero h hq] at hs
  rw [History.displacement,Int.cast_sub]
  exact hs

/-- E:tt-index-mgf as a tail bound. The first bin is free in I, as in L:tt-uniform-tilt. -/
theorem tilt_sum (hf : Measurable f) (hc : ClockLaw (P.map f))
    (hX : ∀ᵐ ω ∂P, Cutting (f ω)) {A G H w s l b U t : ℝ} (hA : 0 < A) (hG : 0 < G) (hH : 0 < H)
    (hb : 0 < b) (hl : 0 ≤ l) (hU : 0 < U) (ht : 0 < t)
    (hw : ∀ s : Finset ℤ, ∑ d ∈ s, Real.exp (-(A*(l*U/b)*|(d:ℝ)|)) ≤ H)
    (hZ : TiltBins A G w s l b U t P f) (a : ℝ) {m : ℕ} (hm : 0 < m) (I : Finset ℤ) (y : ℝ) :
    P.real {ω | ¬ ∀ q : History, Diameter.panel a (m*t) (f ω) q → ⌊(q.start:ℝ)/U⌋ ∈ I →
      (s*q.displacement - III2.cost w q)/b ≤ m*(Real.log (G*H)/A + l*U/b) + y/A} ≤
        I.card*Real.exp (-y) := by
  have hprob : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  choose Z hZ using fun (j : ℕ) (i : ℤ) => hZ (a+j*t) (i*U)
  have hall := ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (hZ j i).2.2.2.2
  have hq := sharp_tail hA hG hH hw m I y Z (fun j _ i => ⟨(hZ j i).2.2.1,(hZ j i).2.2.2.1⟩)
    (panels_separate hc ht a m Z (fun j i => (hZ j i).1) (fun j i => (hZ j i).2.1))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) hq
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply hf.aemeasurable _)
  filter_upwards [hall,hX] with ω hω hcut hbad
  by_contra hgood
  refine hbad fun q hq hi => ?_
  obtain ⟨p₁,p₂,p₃,p₄,-⟩ := cut_path hcut ht hm hq w
  have p₅ := cut_displacement hcut ht hm hq
  set p := splicePanel q a t
  have h₁ : ¬ _ := fun h => hgood ⟨binPath U p,by rw [binPath,p₃]; exact hi,h⟩
  have h₁ := not_lt.mp h₁
  have h₂ : ∀ j ∈ Finset.range m,
      (s*(p j).displacement-III2.cost w (p j))/b + l*U/b*|(binPath U p (j+1):ℝ)-binPath U p j| -
        l*U/b ≤ Z j (binPath U p j) (f ω) := fun j hj => by
    have hj := Finset.mem_range.mp hj
    have h₃ := hω j _ _ (p₁ j hj) (bin_contains p₂ hU hj)
    have h₄ := mul_le_mul_of_nonneg_left (bin_change p₂ hU hj) (by positivity : 0 ≤ l*U/b)
    have h₅ : l*U/b*(|((p j).displacement:ℝ)|/U+1) =
        l*|((p j).displacement:ℝ)|/b+l*U/b := by field_simp
    have h₆ : (s*(p j).displacement+l*|((p j).displacement:ℝ)|-III2.cost w (p j))/b =
        (s*(p j).displacement-III2.cost w (p j))/b+l*|((p j).displacement:ℝ)|/b := by ring
    linarith
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    p₄,p₅] at h₃
  rw [mul_add]
  linarith

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
