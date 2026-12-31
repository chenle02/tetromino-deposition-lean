/-
Le Chen. Square V.3 Chapter 20. Tight mass from the integral packing alternative, the one-box
loss and disjoint certificates. Compare Shells.Interior.CheapScale.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Disjoint
public import TetrominoDeposition.Sh.PanelBands.Flow
public import TetrominoDeposition.Sh.PanelBands.Force
public import TetrominoDeposition.Shells.Interior.CheapHalf
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.PanelBands

open Graphical Shells
open Variables (Scales)
open Cell (AxisZ)
open Cuts.Parts.Supply.Meetings (BinLoss)
universe u

lemma retain {a b v d r : ℝ} {X : AxisZ} {J : Set ℤ} {k : ℕ}
    (hd : 0 < d+r) (hp : Packed a b v d J X (2*k))
    (hl : ¬ ∃ p, BoxCrossing v a b (-r) J X p) :
    ManyCrossings v a b (2*d+r) J k X := by
  obtain ⟨p,hu,ha,hc⟩ := hp
  obtain ⟨e,hle⟩ := Interior.cheap_half hd (fun j => Refill.cost v (p j))
    (fun j => le_of_not_gt fun h => hl ⟨p j,⟨(hu j).1,h.le⟩,(hu j).2⟩) hc
  exact ⟨p ∘ e,fun j => ⟨⟨(hu _).1,hle j⟩,(hu _).2⟩,
    fun _ _ hij => ha (e.injective.ne hij)⟩

lemma tight {g : ℝ → ℝ} {S : Scales} (hg : Cuts.Speed.{u} g)
    (hs : S.Physical g) (loss : BinLoss.{u}) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, a+t ≤ 0 → ∀ y : ℤ,
      ∀ J : Set ℤ, J.Finite → J ⊆ siteWindow y (D*S.W t) →
      ∀ l : ℝ, l ≤ D*S.B t →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        P.real {ω | ¬ Light a (a+t) (g 0) l J (Anchor.axis (N ω)) n} ≤ ε := by
  obtain ⟨k,d,r,t₀,hk,hd,hr,_,htail⟩ := tail_of_loss loss hg hs
  obtain ⟨R,hR,hlo⟩ := lower_cost hs hd hr hk htail D (half_pos hε)
  obtain ⟨p,hp,hf⟩ := force hs hd hr hk htail hD (by positivity : 0 < 2*D+R)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_left (0:ℝ) (1-p))
    (max_lt zero_lt_one (sub_lt_self _ hp))
  obtain ⟨n,hn,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨2*n,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hlo,hf]
    with t ht hlow hforce a ha y J hJ hj l hl Ω _ P _ N hN
  have G := gridData hN
  have := G.probability
  obtain ⟨A,B,hA,hB,hAB⟩ := crossings G Cell.certificateComparison (g 0)
    a (a+t) (lt_add_of_pos_right _ ht) J hJ ((2*D+R)*S.B t) n hn
  have hsingle := hforce a ha y J hJ hj Ω P N hN B hB
  have hmany : (law P N).real A ≤ ((law P N).real B)^n := by
    rw [measureReal_def,measureReal_def,← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) hAB
  have hmass : (P.prod P).real (sample N ⁻¹' A) ≤ ε/2 := by
    rw [measureReal_def,G.pres.measure_preimage hA.1.nullMeasurableSet]
    exact hmany.trans ((pow_le_pow_left₀ measureReal_nonneg
      (hsingle.trans (le_max_right _ _)) n).trans (le_of_lt hsmall))
  let bad := {ω | ¬ Light a (a+t) (g 0) l J (Anchor.axis (N ω)) (2*n)}
  have he : (P.prod P).real (univ ×ˢ bad) = P.real bad := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul]; rfl
  change P.real bad ≤ ε
  rw [← he]
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (hlow a ha y J hj Ω P N hN) hmass).trans_eq (add_halves ε)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.reg,(Measure.quasiMeasurePreserving_snd (μ := P)).ae (regular_ae hN)]
    with ω hx hw hbad
  obtain ⟨q,hq,hapart,hcost⟩ := (bandFlow _ (Anchor.axis_regular hw)
    (CuttingPlanarity.cutting _) a (a+t) (lt_add_of_pos_right _ ht) J hJ (g 0) l _
    (by positivity : 0 < 2*n)).resolve_left hbad.2
  have hq' : Packed a (a+t) (g 0) (D*S.B t) J (sample N ω) (2*n) :=
    ⟨q,fun i => ⟨(sample_across ha).mpr (hq i).1,(hq i).2⟩,hapart,
      hcost.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))⟩
  apply or_iff_not_imp_left.mpr
  intro hgood
  apply (hA.2 _ hx).mpr
  rw [add_mul,mul_assoc]
  have ht' := hs.pos _ ht
  exact retain (by positivity) hq' hgood

end TetrominoDeposition.Sh.PanelBands
