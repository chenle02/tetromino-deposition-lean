/-
Le Chen. Square V.3 Chapter 20. Both uses of V.1 bin loss. The cost cutoff allows two decision
layers at the final instant so no exceptional random boundary is selected.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Trials
public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Shells.Interior.CheapBin
public import TetrominoDeposition.Shells.Variables.UnitRates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
namespace TetrominoDeposition.Sh.PanelBands

open Graphical Shells
open Variables (Scales)
open Cell (AxisZ)
open Cuts.Parts.Supply.Meetings (BinLoss panel)

universe u

/-- A single bound at each bin applies at any signed cost threshold. -/
def Tail (S : Scales) (v k d r t₀ : ℝ) : Prop :=
  ∀ t : ℝ, t₀ ≤ t → ∀ a : ℝ, a+t ≤ 0 → ∀ i : ℤ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ J : Set ℤ, ∀ h z : ℝ, h+2 ≤ z*S.B t →
      (P.prod P).real {ω | Trial v a (a+t) h J (siteWindow i (d*S.W t)) (sample N ω)} ≤
        Real.exp (r*z-k)

lemma tail_of_loss (h : BinLoss.{u}) {g : ℝ → ℝ} {S : Scales} (hg : Cuts.Speed.{u} g)
    (hs : S.Physical g) :
    ∃ k d r t₀ : ℝ, 0 < k ∧ 0 < d ∧ 0 < r ∧ 1 ≤ t₀ ∧ Tail.{u} S (g 0) k d r t₀ := by
  obtain ⟨k,d,r,t₀,hk,hd,hr,ht₀,hL⟩ := h g S hg hs
  refine ⟨k,d,r,t₀,hk,hd,hr,ht₀,?_⟩
  intro t ht a ha i Ω _ P _ N hn J l z hl
  have ht' := zero_lt_one.trans_le (ht₀.trans ht)
  have hB := hs.pos _ ht'
  obtain ⟨L,_,hm,hi,he⟩ := hL t ht a ha i Ω P N hn
  let Y := fun ω => L (panel a t (N ω)) / S.B t
  have heq : (fun ω => Real.exp (-r * Y ω)) =
      (fun ω => Real.exp (-r * L (panel a t (N ω)) / S.B t)) := by
    ext ω
    rw [mul_div_assoc]
  have hi' : Integrable (fun ω => Real.exp (-r * Y ω)) P := heq.symm ▸ hi
  have he' : mgf Y P (-r) ≤ Real.exp (-k) := by
    rw [mgf,heq]
    exact he
  have htail := (measure_le_le_exp_mul_mgf z (neg_nonpos.mpr hr.le) hi').trans
    (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le)
  rw [neg_neg,← Real.exp_add,← sub_eq_add_neg] at htail
  have hu : (P.prod P).real (univ ×ˢ {ω | Y ω ≤ z}) ≤ Real.exp (r*z-k) := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul]
    exact htail
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae hm] with ω hw
  rintro ⟨p,hp,hi⟩
  obtain ⟨q,hq,hq',hc⟩ := panel_of_box ((sample_box ha).mp hp) (le_add_of_nonneg_right ht'.le)
  have hl' : L (panel a t (N ω.2)) ≤ SlabCost.cost (g 0) q :=
    hw.2 ⟨q,hq,hq'.symm ▸ hi,rfl⟩
  exact ⟨mem_univ _,(div_le_iff₀ hB).mpr (by linarith only [hl',hc,hl])⟩

lemma trial_bound {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hn : Clocks P N)
    {S : Scales} {v k d r t₀ t a h z : ℝ} {J : Set ℤ} {i : ℤ} {E : Set AxisZ}
    (htail : Tail.{u} S v k d r t₀) (ht : t₀ ≤ t) (ha : a+t ≤ 0) (hl : h+2 ≤ z*S.B t)
    (he : Reads (Trial v a (a+t) h J (siteWindow i (d*S.W t))) E) :
    (law P N).real E ≤ Real.exp (r*z-k) := by
  have hd := gridData hn
  rw [measureReal_def,← hd.pres.measure_preimage he.1.nullMeasurableSet]
  refine le_trans ?_ (htail t ht a ha i Ω P N hn J h z hl)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hd.reg] with ω hw using (he.2 _ hw).mp

end TetrominoDeposition.Sh.PanelBands
