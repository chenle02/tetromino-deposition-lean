/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Apply the simultaneous
penalty at a translated output time.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofHigh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

open Anchor (pre)

/-- Keep the book's one-sided simultaneous test. -/
def Penalty (v : ℝ) (B : ℝ → ℝ) (t₀ C c : ℝ) : Prop :=
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∀ T : Time, t₀ ≤ (T : ℝ) → ∀ z : ℝ, 1 ≤ z →
        ∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ 2 * (B T)^2) →
          P.real {ω | ∃ s : Time, s ≤ T ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
            best (3/4) (N ω) full s T x y = ↑q ∧
            z * B T < q - ((T : ℝ) - s) * v + |(x : ℝ) - y| / (2 * B T)} ≤
              C * Real.exp (-(c*z))

lemma axis_world {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks 1 P N M) :
    Slab.World (P.prod P) (Prod.map (Cell.stored N M) (Cell.stored N M)) := by
  have he : Prod.map (Cell.stored N M) (Cell.stored N M) =ᵐ[P.prod P] Slab.two N := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (Slab.true_flags hm),
      (Measure.quasiMeasurePreserving_snd (μ := P)).ae (Slab.true_flags hm)] with w hl hr
    simp only [Slab.two,Prod.map,Cell.stored,comp_apply,Cell.clocksOf,hl,hr]
  have h := Slab.model hm.1
  constructor
  · filter_upwards [he,h.regular] with w e h using e.symm ▸ h
  · intro r
    obtain ⟨A,ha,hA⟩ := h.atCut r
    refine ⟨A,ha,?_⟩
    filter_upwards [he,hA] with w e h using e.symm ▸ h

/-- A path with given endpoints can be replaced by a winner for the
same pair. The negative-infinity branch is excluded by the path. -/
lemma finite_best (paths : UprightPaths.{u}) {n : Counts} (hn : good n)
    {t : Time} {p : History} (hp : path n (pre t) (pre 0) p) :
    ∃ q : ℝ, best (3/4) n full 0 t p.finish p.start = ↑q ∧ pay p ≤ q := by
  have hs := paths.maxima n hn (pre t) (pre 0) (Anchor.span_pre bot_le)
  rcases hs.1 p.finish p.start 0 with hh|⟨q,_,_,_,hq,_,hb⟩
  · exact (hh.2.2 ⟨p,hp,rfl,rfl⟩).elim
  · rw [← ((paths.agreement n hn).2 0 t bot_le p.start).2.1 p.finish]
    exact ⟨_,hq,hb p hp rfl rfl⟩

lemma high_tail (paths : UprightPaths.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) {t₀ C c : ℝ} (hI : Penalty.{u} (v 0) S.B t₀ C c)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (hw : Slab.World P f) {t : ℝ} (ht : max S.t₀ t₀ ≤ t)
    (a z y : ℝ) (hy : 1 ≤ y) :
    P.real {ω | High (S.B t) (v 0) (S.W t) a t z y (f ω)} ≤ C * Real.exp (-(c*y)) := by
  have ht₀ := hS.t₀_pos.trans_le ((le_max_left _ _).trans ht)
  have hB := hS.pos t ht₀
  let T : Time := ⟨t,ht₀.le⟩
  obtain ⟨N,hn,ha⟩ := hw.window paths (a+t)
  let J := Ico z (z+S.W t)
  have hJ : ∀ i ∈ {i : ℤ | (i:ℝ) ∈ J}, ∀ j ∈ {j : ℤ | (j:ℝ) ∈ J},
      |(i:ℝ)-j| ≤ 2*(S.B T)^2 := by
    rintro i ⟨hi,hi'⟩ j ⟨hj,hj'⟩
    change (i:ℝ) < z + (S.B t)^2 at hi'
    change (j:ℝ) < z + (S.B t)^2 at hj'
    change |(i:ℝ)-j| ≤ 2*(S.B t)^2
    rw [abs_le]
    constructor <;> linarith
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (hI Ω P N hn T ((le_max_right _ _).trans ht) y hy _ hJ)
  filter_upwards [ha] with ω hω hh
  have he : ∀ s ∈ Ico 0 t, ∀ z, Launch (f ω) (a+s) z ↔
      Launch (Anchor.axis (N ω)) (-t+s) z := by
    intro s hs z
    have h := hω.2 (-t+s) (by linarith [hs.2]) z
    rw [show -t+s+(a+t) = a+s by ring] at h
    exact h.symm
  obtain ⟨p,hp,hz,hu⟩ := high_move he hh
  have hd := Diameter.panel_duration hp
  have hp' : path (N ω) (pre T) (pre 0) p := by
    change p.Across (Anchor.axis (N ω)) none (before (-t)) (before (-((0:Time):ℝ)))
    simpa only [NNReal.coe_zero,neg_zero,neg_add_cancel,Diameter.panel] using hp
  obtain ⟨q,hq,hb⟩ := finite_best paths hω.1 hp'
  refine ⟨0,bot_le,p.start,hz,p.finish,q,hq,?_⟩
  change y * S.B t < q - (t - ((0:Time):ℝ))*v 0 + |(p.finish:ℝ)-p.start|/(2*S.B t)
  rw [NNReal.coe_zero,sub_zero]
  rw [History.displacement,Int.cast_sub,Upright.cost,hd] at hu
  change y < |(p.finish:ℝ)-p.start| / (2*(S.B t)^2) - (v 0*t-pay p)/S.B t at hu
  field_simp at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_right hb hB.le]

lemma uniform_bins (paths : UprightPaths.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) {t₀ C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Cell.Bits} (hm : MarkedClocks 1 P N B)
    (hI : Penalty.{u} (v 0) S.B t₀ C c) :
    BinsWith (c/2) (Diameter.levelBound C (c/2)) (max S.t₀ t₀) (P.prod P)
      (Prod.map (Cell.stored N B) (Cell.stored N B)) S (v 0) := by
  have hw := axis_world hm
  have hs := Cell.stored_meas hm
  refine binsWith_of_tail (hs.prodMap hs) hw.regular hC (half_pos hc) ?_
  intro t ht a z n
  rw [show 2*(c/2)*((n:ℝ)+1) = c*(n+1) by ring]
  exact high_tail paths hS hI hw ht a z _ (by simp)

end TetrominoDeposition.Sh.Upright.TiltedPanel
