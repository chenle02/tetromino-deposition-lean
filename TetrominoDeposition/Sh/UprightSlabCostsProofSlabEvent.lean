/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. The countable local
success event on the full axis. Adapted from Shells.Costs.SlabEvent and
Shells.Diameter.ReadSite.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofSlabSum
public import TetrominoDeposition.Shells.Costs.SlabEvent

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells
open Shells.Variables (Scales Shape)
open Cell (AxisZ)

open Diameter (Visible Region readHistory readSet readSet_meas readHistory_iff readHistory_valid
  read_start read_finish)
open Shells.Costs (layer_mono Tested tested_countable allowance_continuous errB_continuous
  shape_continuous outer_layers inner_layers)
open Interior (allowance)
open Topology

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- The stamps of a script depend on the clocks. Its tags and moves,
and hence its reward, are fixed. -/
lemma cost_visible {c d : Layer} (i j : ℤ) (w : ℝ) {R : Set ℝ} (hR : MeasurableSet R) :
    Visible (id : AxisZ → AxisZ) fun X => ∃ p, Endpoints X none c d i j p ∧ cost w p ∈ R := by
  have hm (s : Diameter.Script) : Measurable (fun X => cost w (readHistory c d s X)) := by
    simp only [cost, pay, Bar.historyReward, History.duration, readHistory, List.map_map,
      Function.comp_def, Diameter.readDecision, Bar.actionReward]
    exact measurable_const
  have H : Visible (id : AxisZ → AxisZ) fun X =>
      ∃ s, X ∈ readSet c d s ∧ ((readHistory c d s X).start = i ∧
        (readHistory c d s X).finish = j) ∧ cost w (readHistory c d s X) ∈ R := by
    refine Visible.ex fun s => Visible.and (Visible.of_meas (readSet_meas c d s))
      (Visible.of_meas ?_)
    exact (((read_start c d s) (measurableSet_singleton i)).inter
      ((read_finish c d s) (measurableSet_singleton j))).inter (hm s hR)
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨s,hs,hij,hr⟩
    exact ⟨_, ⟨readHistory_valid hX hs,hij⟩,hr⟩
  · rintro ⟨p,⟨hp,hij⟩,hr⟩
    obtain ⟨s,hs,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨s,hs,hij,hr⟩

lemma pair_visible (w ε δ b s : ℝ) (F : Shape) (c d : Layer) (i j : ℤ) :
    Visible (id : AxisZ → AxisZ) fun X => PairFit X w F ε δ b s c d i j := by
  have h₁ := (cost_visible (c := c) (d := d) i j w (R :=
    Iio ((1-ε)*F.Φ (time d-time c) ((j:ℝ)-i)-b)) measurableSet_Iio).neg
  have h₂ := cost_visible (c := c) (d := d) i j w (R :=
    Iic ((1+ε)*F.Φ (time d-time c) ((j:ℝ)-i)+b)) measurableSet_Iic
  refine (h₁.and ((Visible.const (|(j:ℝ)-i| ≤ (1+δ)*F.q*(time d-time c))).imp
    ((Visible.const (s ≤ time d-time c)).imp h₂))).congr fun X _ => ?_
  refine and_congr ?_ (imp_congr_right fun _ => imp_congr_right fun _ => ?_)
  · constructor
    · intro h p hp
      by_contra hh
      exact h ⟨p,hp,not_le.mp hh⟩
    · rintro h ⟨p,hp,hh⟩
      exact not_lt.mpr (h p hp) hh
  · constructor
    · rintro ⟨p,⟨h₁,h₂,h₃⟩,h₄⟩; exact ⟨p,h₁,h₂,h₃,h₄⟩
    · rintro ⟨p,h₁,h₂,h₃,h₄⟩; exact ⟨p,⟨h₁,h₂,h₃⟩,h₄⟩

/-- Equal launches in a closed slab give the same comparisons there. -/
lemma pair_agree {X Y : AxisZ} {a t : ℝ}
    (h : ∀ u ∈ Icc a (a+t), ∀ z : Cell.Tag, (Launch X u z ↔ Launch Y u z))
    {w ε δ b s : ℝ} {c d : Layer} {i j : ℤ} (hc : a ≤ time c) (hd : time d ≤ a+t)
    (hf : PairFit X w F ε δ b s c d i j) : PairFit Y w F ε δ b s c d i j := by
  have hin : ∀ u : ℝ, c ≤ before u → after u ≤ d → u ∈ Icc a (a+t) := fun u h₁ h₂ =>
    ⟨hc.trans (layer_mono h₁),(layer_mono h₂).trans hd⟩
  constructor
  · rintro p ⟨hp,hs⟩
    exact hf.1 p ⟨Diameter.splice_persist hp fun u h₁ h₂ e => (h u (hin u h₁ h₂) _).symm,hs⟩
  · intro h₁ h₂
    obtain ⟨p,hp,h₃⟩ := hf.2 h₁ h₂
    exact ⟨p,Diameter.splice_persist hp fun u h₁ h₂ e => h u (hin u h₁ h₂) _,h₃⟩

/-- Both inequalities on the full axis after passing from the rational tests. -/
def OnAxis (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (a T y u : ℝ) (X : AxisZ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d →
    a ≤ time c → time d ≤ a+T → time c < time d →
    ∀ i j : ℤ,
      let h := time d - time c
      let z := (j:ℝ) - i
      let A := allowance S T y u h i j
      (∀ p, Endpoints X none c d i j p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ cost v p) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none c d i j p ∧
        cost v p ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

theorem slab_event (hS : S.Physical v) (hF : F.Valid S v B₀) {w ε δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) {T a y u : ℝ} (hT : 1 ≤ T) (hu : 1 ≤ u) :
    ∃ A : Set AxisZ, MeasurableSet A ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
      (∀ X, RegularAxis X → SlabFit X S w F ε δ C k a T y u → X ∈ A) ∧
      ∀ X, RegularAxis X → X ∈ A → OnAxis S w F ε (C+1) k a T y u X := by
  have hT₀ : 0 ≤ T := by linarith only [hT]
  let U : ℝ → ℤ → ℤ → ℝ := fun h i j => allowance S T y u h i j
  have hU : ∀ h i j, 1 ≤ U h i j := fun h i j => by
    have h₁ : 0 ≤ T/max 1 h := div_nonneg hT₀ (le_max_of_le_left zero_le_one)
    have h₂ : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y|/S.errW T :=
      div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (hS.errW_pos T).le
    have h₃ := Real.log_nonneg (show 1 ≤ 2+T/max 1 h by linarith only [h₁])
    have h₄ := Real.log_nonneg
      (show 1 ≤ 2+min |(i:ℝ)-y| |(j:ℝ)-y|/S.errW T by linarith only [h₂])
    simp only [U,allowance]; linarith only [h₃,h₄,hu]
  let Fit : AxisZ → Layer → Layer → ℤ → ℤ → Prop := fun X c d i j =>
    PairFit X w F ε δ (C*S.errB (time d-time c)*(U (time d-time c) i j)^k)
      (C*(U (time d-time c) i j)^k) c d i j
  have : Countable {c | Tested a T c} := (tested_countable a T).to_subtype
  have hvis : Visible (id : AxisZ → AxisZ) fun X =>
      ∀ c d : {c | Tested a T c}, ∀ i j : ℤ, time c.1 < time d.1 → Fit X c.1 d.1 i j :=
    Visible.all fun c => Visible.all fun d => Visible.all fun i => Visible.all fun j =>
      (Visible.const _).imp (pair_visible w ε δ _ _ F c.1 d.1 i j)
  obtain ⟨A,hA,hr⟩ := hvis
  refine ⟨A,hA,?_,?_,?_⟩
  · intro X Y hX hY hs
    refine propext ((hr X hX).trans (Iff.trans ?_ (hr Y hY).symm))
    have key : ∀ X Y : AxisZ, (∀ t ∈ Icc a (a+T), ∀ z : Cell.Tag,
        (Launch X t z ↔ Launch Y t z)) →
        (∀ c d : {c | Tested a T c}, ∀ i j : ℤ, time c.1 < time d.1 → Fit X c.1 d.1 i j) →
        ∀ c d : {c | Tested a T c}, ∀ i j : ℤ, time c.1 < time d.1 → Fit Y c.1 d.1 i j :=
      fun X Y h hf c d i j ht =>
        pair_agree h (Tested.mem hT₀ c.2).1 (Tested.mem hT₀ d.2).2 (hf c d i j ht)
    exact ⟨key X Y fun t ht z => hs t ht z trivial,
      key Y X fun t ht z => (hs t ht z trivial).symm⟩
  · intro X hX hf
    exact (hr X hX).mpr fun c d i j ht => hf c.1 d.1 c.2.layer d.2.layer
      (Tested.mem hT₀ c.2).1 (Tested.mem hT₀ d.2).2 ht i j
  · intro X hX hXA
    have hf := (hr X hX).mp hXA
    intro c d hc hd h₁ h₂ h₃ i j
    set h := time d-time c with hhd
    have hh : 0 < h := sub_pos.mpr h₃
    let x := (j:ℝ)-i
    let σ := S.errB h*(U h i j)^k
    have hσ : 0 < σ := mul_pos (hS.errB_pos h)
      (pow_pos (by linarith only [hU h i j]) k)
    have cU : ContinuousAt (fun h => U h i j) h := allowance_continuous hT₀ i j
    have cB := errB_continuous hS h
    have cΦ := shape_continuous hF hh x
    have cb : ContinuousAt (fun h => C*S.errB h*(U h i j)^k) h :=
      (continuousAt_const.mul cB).mul (cU.pow k)
    have c₁ : ContinuousAt (fun h => (1-ε)*F.Φ h x-C*S.errB h*(U h i j)^k) h :=
      (continuousAt_const.mul cΦ).sub cb
    have c₂ : ContinuousAt (fun h => (1+ε)*F.Φ h x+C*S.errB h*(U h i j)^k) h :=
      (continuousAt_const.mul cΦ).add cb
    have hstay : ∀ η : ℝ, η ≤ σ/(4*(|w|+1)) → |w| * (η+η) ≤ σ/2 := by
      intro η hη
      rw [le_div_iff₀ (by positivity)] at hη
      rcases le_or_gt 0 η with hp | hp
      · linarith only [hη,hp]
      · have := mul_nonneg (abs_nonneg w) (neg_nonneg.mpr hp.le)
        linarith only [this,hσ]
    constructor
    · -- the lower bound, from tested layers outside
      rintro p ⟨hp,hps,hpf⟩
      have g : ∀ᶠ h' in 𝓝 h, (1-ε)*F.Φ h x-C*S.errB h*(U h i j)^k-σ/2 <
          (1-ε)*F.Φ h' x-C*S.errB h'*(U h' i j)^k :=
        c₁.eventually_const_lt (by dsimp only; linarith only [hσ])
      obtain ⟨η,hη,hg⟩ := Metric.eventually_nhds_iff.mp g
      let ζ := min (η/2) (σ/(4*(|w|+1)))
      have hζ : 0 < ζ := by positivity
      obtain ⟨c',d',tc,td,lc,ld,sc,sd⟩ := outer_layers hζ h₁ h₂ h₃
      have oc := layer_mono lc
      have od := layer_mono ld
      obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := prolong hX hc hd tc.layer td.layer lc ld hp w
      have hlt : time c' < time d' := by linarith only [oc,od,h₃]
      have k₁ := (hf ⟨c',tc⟩ ⟨d',td⟩ i j hlt).1 o ⟨ho,ho₁.trans hps,ho₂.trans hpf⟩
      have k₂ := hg (y := time d'-time c') (by
        rw [Real.dist_eq,abs_lt]
        have : ζ ≤ η/2 := min_le_left _ _
        constructor <;> simp only [hhd] <;> linarith only [sc,sd,oc,od,this,hη])
      have k₃ := hstay ζ (min_le_right _ _)
      have k₄ := mul_le_mul_of_nonneg_left
        (show (time c-time c')+(time d'-time d) ≤ ζ+ζ by linarith only [sc,sd]) (abs_nonneg w)
      change (1-ε)*F.Φ (time d'-time c') x-_ ≤ _ at k₁
      change (1-ε)*F.Φ h x-(C+1)*S.errB h*(U h i j)^k ≤ _
      have k₅ : (C+1)*S.errB h*(U h i j)^k = C*S.errB h*(U h i j)^k+σ := by
        simp only [σ]; ring
      rw [k₅]
      linarith only [k₁,k₂,k₃,k₄,ho₃]
    · -- the upper bound, from tested layers inside
      intro hcone hlong
      have hUk : 0 < (U h i j)^k := pow_pos (by linarith only [hU h i j]) k
      have hlong' : (C+1)*(U h i j)^k ≤ h := hlong
      have hcone' : |x| ≤ F.q*h := hcone
      have g₁ : ∀ᶠ h' in 𝓝 h, (1+ε)*F.Φ h' x+C*S.errB h'*(U h' i j)^k <
          (1+ε)*F.Φ h x+C*S.errB h*(U h i j)^k+σ/2 :=
        c₂.eventually_lt_const (by dsimp only; linarith only [hσ])
      have g₂ : ∀ᶠ h' in 𝓝 h, C*(U h' i j)^k < h' :=
        ContinuousAt.eventually_lt (continuousAt_const.mul (cU.pow k)) continuousAt_id
          (by change C*(U h i j)^k < h; linarith only [hlong',hUk])
      have g₃ : ∀ᶠ h' in 𝓝 h, |x| < (1+δ)*F.q*h' :=
        (continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds (by
          change |x| < (1+δ)*F.q*h
          have := mul_pos (mul_pos hδ hF.q_pos) hh
          linarith only [this,hcone']))
      obtain ⟨η,hη,hg⟩ := Metric.eventually_nhds_iff.mp (g₁.and (g₂.and g₃))
      let ζ := min (η/2) (σ/(4*(|w|+1)))
      have hζ : 0 < ζ := by positivity
      obtain ⟨c',d',tc,td,lc,ld,hlt,sc,sd⟩ := inner_layers hζ h₁ h₂ h₃
      have oc := layer_mono lc
      have od := layer_mono ld
      obtain ⟨m₁,m₂,m₃⟩ := hg (y := time d'-time c') (by
        rw [Real.dist_eq,abs_lt]
        have : ζ ≤ η/2 := min_le_left _ _
        constructor <;> simp only [hhd] <;> linarith only [sc,sd,oc,od,this,hη])
      obtain ⟨p,hp,hp₁,hp₂,hp₃⟩ := (hf ⟨c',tc⟩ ⟨d',td⟩ i j hlt).2 m₃.le m₂.le
      obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := prolong hX tc.layer td.layer hc hd lc ld hp w
      refine ⟨o,⟨ho,ho₁.trans hp₁,ho₂.trans hp₂⟩,?_⟩
      have k₃ := hstay ζ (min_le_right _ _)
      have k₄ := mul_le_mul_of_nonneg_left
        (show (time c'-time c)+(time d-time d') ≤ ζ+ζ by linarith only [sc,sd]) (abs_nonneg w)
      change _ ≤ (1+ε)*F.Φ (time d'-time c') x+_ at hp₃
      change _ ≤ (1+ε)*F.Φ h x+(C+1)*S.errB h*(U h i j)^k
      have k₅ : (C+1)*S.errB h*(U h i j)^k = C*S.errB h*(U h i j)^k+σ := by
        simp only [σ]; ring
      rw [k₅]
      change _ < _ at m₁
      linarith only [hp₃,m₁,k₃,k₄,ho₃]

end TetrominoDeposition.Sh.Upright.Slab
