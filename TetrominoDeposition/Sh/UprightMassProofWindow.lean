/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Fit every initial entry into the
common-site window, uniformly in the gap exponent. Compare Exchange.CommonTransfer.scale_room
for the one-cell size convention. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofProject
public import TetrominoDeposition.Exchange.CutsScales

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

open Shells
open Anchor (pre)
open Exchange (Whole toSlab toSlab_site moveLayer)
open Witness (ticket)

variable {Y : Cell.AxisZ} {H r : Time} {p q : History} {l : Ordered.Offers}
  {y x : ℤ} {W β s t : ℝ}

variable {g : ℝ → ℝ}

lemma start_bound (hd : d.Allowed S C₀ c₀) (i : ℤ) (hi : d.starts i) :
    |(i:ℝ)| ≤ C₀ * d.n^d.a * S.W d.n := by
  obtain ⟨-,-,-,-,hor,hgap⟩ := hd
  have hj : (0:ℝ) ≤ d.list.j ∧ (d.list.j:ℝ) ≤ C₀*d.n^d.a*S.W d.n := by
    rcases hor with hz|⟨k,hk⟩
    · let k : Fin d.list.size := ⟨0,d.list.nonempty⟩
      have ht : (d.list.site k:ℝ) < d.list.j := by exact_mod_cast (hgap k).1
      constructor
      · simp [hz]
      linarith [(hgap k).2.2,show (d.list.j:ℝ) = 0 by simp [hz]]
    · have ht : (d.list.site k:ℝ) < d.list.j := by exact_mod_cast (hgap k).1
      constructor <;> linarith [(hgap k).2.2,show (d.list.site k:ℝ) = 0 by simp [hk]]
  rcases hi with rfl|⟨k,rfl⟩
  · rw [abs_of_nonneg hj.1]; exact hj.2
  have ht : (d.list.site k:ℝ) < d.list.j := by exact_mod_cast (hgap k).1
  exact abs_le.mpr ⟨by linarith [(hgap k).2.2],ht.le.trans hj.2⟩

lemma room (phys : S.Physical g) (hζ : 0 < ζ) :
    ∃ r : ℝ, ∀ d : Data, r ≤ d.n → d.Allowed S C₀ c₀ → d.LateRegime S ζ →
      ∀ i, d.starts i → i ∈ siteWindow 0 (S.W ((d.H:ℝ)^(1-ζ/(2+2*ζ)))) := by
  have ha := phys.a_pos
  have hlim := (tendsto_rpow_atTop (show 0 < S.a*ζ/2 by positivity)).eventually_ge_atTop
    (C₀*S.R^2)
  obtain ⟨r,hr⟩ := eventually_atTop.mp hlim
  refine ⟨max r S.t₀,fun d hn hd hz i hi => ?_⟩
  have hn0 := zero_lt_one.trans_le hd.1
  have hs : (d.H:ℝ)^(1-ζ/(2+2*ζ)) = d.n^(1+ζ/2) := by
    rw [hz.1,← Real.rpow_mul hn0.le]
    congr 1
    field_simp
    ring
  have ht : d.n ≤ d.n^(1+ζ/2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd.1
      (show (1:ℝ) ≤ 1+ζ/2 by linarith)
  have hq : d.n^(1+ζ/2)/d.n = d.n^(ζ/2) := by
    rw [Real.rpow_add hn0,Real.rpow_one,mul_div_cancel_left₀ _ hn0.ne']
  have hw := Exchange.Early.width_ratio phys (le_trans (le_max_right _ _) hn) ht
  rw [hq,← Real.rpow_mul hn0.le] at hw
  have he : S.a*ζ/2+d.a ≤ ζ/2*(2*S.a) := by
    have ha' : eta S ≤ S.a := min_le_left _ _
    nlinarith [hz.2]
  change |(i:ℝ)-0| ≤ _
  rw [sub_zero,hs]
  refine (start_bound hd i hi).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le phys.R_ge) 2)
  rw [show S.R^2 * (C₀ * d.n^d.a * S.W d.n) = C₀*S.R^2 * d.n^d.a * S.W d.n by ring]
  refine le_trans ?_ hw
  have hW : 0 ≤ S.W d.n := sq_nonneg _
  apply mul_le_mul_of_nonneg_right _ hW
  refine (mul_le_mul_of_nonneg_right (hr _ (le_trans (le_max_left _ _) hn))
    (Real.rpow_nonneg hn0.le d.a)).trans ?_
  rw [← Real.rpow_add hn0]
  exact Real.rpow_le_rpow_of_exponent_le hd.1 he

lemma late_event (U : UprightPaths.{u}) (strict : Witness.Strict)
    (phys : S.Physical g) (common : Trace.Common.{u} S) (hP : 0 < P₅)
    (grad : GradientBound.{u} S C₀ c₀ C₅ P₅) (hζ : 0 < ζ) :
    ∃ c : ℝ, 0 < c ∧ OnRange.{u} S C₀ c₀ fun C _ _ P N d => d.LateRegime S ζ →
      P.real {ω | ¬ d.LateSuccess (N ω)} ≤ C * d.n ^ (-c) := by
  have hκ : ζ/(2+2*ζ) ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by positivity,by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith⟩
  obtain ⟨e,c,B,he,hc,hB,hT⟩ := common _ hκ
  obtain ⟨v,hv⟩ := eventually_atTop.mp hT
  obtain ⟨r,hr⟩ := room (C₀ := C₀) (c₀ := c₀) phys hζ
  obtain ⟨s,hs⟩ := growth hP he
  obtain ⟨D,G,-,hG,hg⟩ := grad
  obtain ⟨A,a,hA,ha,hbad⟩ := hg c hc
  refine ⟨c,hc,A+B,max (max a r) (max s v),add_pos hA hB,
    ha.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro d hn hd Ω _ P _ N hN hz
  obtain ⟨⟨ha',hr'⟩,hs',hv'⟩ := (show (a ≤ d.n ∧ r ≤ d.n) ∧ s ≤ d.n ∧ v ≤ d.n by
    simpa only [max_le_iff] using hn)
  have hn0 := zero_lt_one.trans_le hd.1
  have hh := hn0.trans_le hd.2.1
  obtain ⟨hl, -, hu⟩ := hs _ hs'
  have hslack : 5*Real.log (2+d.n)^P₅+5 ≤ (d.H:ℝ)^e := by
    refine le_trans ?_ (hu.trans (Real.rpow_le_rpow hn0.le hd.2.1 he.le))
    nlinarith
  refine failure U strict hN hh (hr d hr' hd hz) (fun i => (hd.2.2.2.2.2 i).1)
    hslack ((hG d).2 hd) (hbad d ha' hd Ω P N hN) ?_
  intro Ω' _ Q _ R hR
  refine (hv _ (hv'.trans hd.2.1) Ω' Q R hR).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn0 hd.2.1 (neg_nonpos.mpr hc.le))
    hB.le

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
