/-
Le Chen. A measurable event that reads one closed slab. The comparison is tested at
countably many layers and passes to all layers by a stay at each end. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Costs.SlabSum
public import TetrominoDeposition.Shells.CostsTarget
public import TetrominoDeposition.Shells.Diameter.ExcessDef

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Shells.Costs

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (allowance CostComparison)
open Diameter (Visible Region)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- A bound on the cost at fixed layers and sites can be read. -/
lemma cost_visible {c d : Layer} (i j : ℤ) (w : ℝ) {R : Set ℝ} (hR : MeasurableSet R) :
    Visible (id : AxisZ → AxisZ) fun X => ∃ p, Endpoints X none c d i j p ∧ p.cost w ∈ R := by
  have H : Visible (id : AxisZ → AxisZ) (fun X => ∃ p : History,
      p.Across (id X) none c d ∧ ((p.start = i ∧ p.finish = j) ∧
        w*(time d-time c)-p.reward ∈ R)) := by
    refine Visible.path measurable_id fun p hp => Visible.of_meas ?_
    exact ((hp.start (measurableSet_singleton i)).inter
      (hp.finish (measurableSet_singleton j))).inter
        ((measurable_const.sub hp.reward) hR)
  refine H.congr fun X _ => exists_congr fun p => ?_
  constructor
  · rintro ⟨hp,hs,hr⟩
    refine ⟨⟨hp,hs⟩,?_⟩
    rwa [History.cost,History.duration,hp.2.1,hp.2.2]
  · rintro ⟨⟨hp,hs⟩,hr⟩
    refine ⟨hp,hs,?_⟩
    rwa [History.cost,History.duration,hp.2.1,hp.2.2] at hr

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

/-- The tested layers: rational times and the two faces. -/
inductive Tested (a T : ℝ) : Layer → Prop
  | first : Tested a T (before a)
  | last : Tested a T (after (a+T))
  | mid (q : ℚ) : a ≤ q → (q:ℝ) ≤ a+T → Tested a T (before q)

lemma tested_countable (a T : ℝ) : {c | Tested a T c}.Countable := by
  refine ((countable_range fun q : ℚ => before (q:ℝ)).union
    ((countable_singleton (before a)).union (countable_singleton (after (a+T))))).mono ?_
  rintro c (h|h|⟨q,-,-⟩)
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inl ⟨q,rfl⟩

lemma Tested.layer {a T : ℝ} {c : Layer} (h : Tested a T c) : IsLayer none c := by
  cases h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inl rfl

lemma Tested.mem {a T : ℝ} (hT : 0 ≤ T) {c : Layer} (h : Tested a T c) :
    a ≤ time c ∧ time c ≤ a+T := by
  cases h with
  | first => exact ⟨le_rfl,by change a ≤ a+T; linarith only [hT]⟩
  | last => exact ⟨by change a ≤ a+T; linarith only [hT],le_rfl⟩
  | mid q h₁ h₂ => exact ⟨h₁,h₂⟩

/-- Tested layers just outside a given pair. -/
lemma outer_layers {a T η : ℝ} (hη : 0 < η) {c d : Layer}
    (h₁ : a ≤ time c) (h₂ : time d ≤ a+T) (h₃ : time c < time d) :
    ∃ c' d', Tested a T c' ∧ Tested a T d' ∧ c' ≤ c ∧ d ≤ d' ∧
      time c-time c' < η ∧ time d'-time d < η := by
  have hc' : ∃ c', Tested a T c' ∧ c' ≤ c ∧ time c-time c' < η := by
    rcases h₁.eq_or_lt with h | h
    · exact ⟨before a,.first,before_le h₁,by
        change time c-a < η; rw [← h]; linarith only [hη]⟩
    · obtain ⟨q,q₁,q₂⟩ := exists_rat_btwn
        (max_lt h (by linarith only [hη] : time c-η < time c))
      refine ⟨before q,.mid q ((le_max_left _ _).trans q₁.le)
        (by linarith only [q₂,h₂,h₃]),before_le q₂.le,?_⟩
      change time c-q < η
      linarith only [(le_max_right a (time c-η)).trans_lt q₁]
  have hd' : ∃ d', Tested a T d' ∧ d ≤ d' ∧ time d'-time d < η := by
    rcases h₂.eq_or_lt with h | h
    · refine ⟨after (a+T),.last,Prod.Lex.le_iff.mpr (.inr ⟨h,Fin.le_last _⟩),?_⟩
      change a+T-time d < η; rw [h]; linarith only [hη]
    · obtain ⟨q,q₁,q₂⟩ := exists_rat_btwn
        (lt_min h (by linarith only [hη] : time d < time d+η))
      refine ⟨before q,.mid q (by linarith only [q₁,h₁,h₃])
        (q₂.le.trans (min_le_left _ _)),le_before q₁,?_⟩
      change (q:ℝ)-time d < η
      linarith only [q₂.trans_le (min_le_right (a+T) (time d+η))]
  obtain ⟨c',x₁,x₂,x₃⟩ := hc'
  obtain ⟨d',y₁,y₂,y₃⟩ := hd'
  exact ⟨c',d',x₁,y₁,x₂,y₂,x₃,y₃⟩

/-- Tested layers just inside a given pair. -/
lemma inner_layers {a T η : ℝ} (hη : 0 < η) {c d : Layer}
    (h₁ : a ≤ time c) (h₂ : time d ≤ a+T) (h₃ : time c < time d) :
    ∃ c' d', Tested a T c' ∧ Tested a T d' ∧ c ≤ c' ∧ d' ≤ d ∧ time c' < time d' ∧
      time c'-time c < η ∧ time d-time d' < η := by
  let m := (time c+time d)/2
  have m₁ : time c < m := by simp only [m]; linarith only [h₃]
  have m₂ : m < time d := by simp only [m]; linarith only [h₃]
  obtain ⟨q,q₁,q₂⟩ := exists_rat_btwn
    (lt_min m₁ (by linarith only [hη] : time c < time c+η))
  obtain ⟨r,r₁,r₂⟩ := exists_rat_btwn
    (max_lt m₂ (by linarith only [hη] : time d-η < time d))
  have q₃ := q₂.trans_le (min_le_left _ _)
  have q₄ := q₂.trans_le (min_le_right _ _)
  have r₃ := (le_max_left _ _).trans_lt r₁
  have r₄ := (le_max_right _ _).trans_lt r₁
  refine ⟨before q,before r,.mid q (by linarith only [q₁,h₁]) (by linarith only [q₃,m₂,h₂]),
    .mid r (by linarith only [r₃,m₁,h₁]) (r₂.le.trans h₂),le_before q₁,before_le r₂.le,
    q₃.trans r₃,?_,?_⟩
  · change (q:ℝ)-time c < η; linarith only [q₄]
  · change time d-r < η; linarith only [r₄]

lemma allowance_continuous {T y u h : ℝ} (hT : 0 ≤ T) (i j : ℤ) :
    ContinuousAt (fun h => allowance S T y u h i j) h := by
  have h₁ : ∀ h : ℝ, 0 < max 1 h := fun h => lt_max_of_lt_left one_pos
  unfold allowance
  refine (ContinuousAt.add continuousAt_const (ContinuousAt.log ?_ ?_)).add continuousAt_const
  · exact continuousAt_const.add
      (continuousAt_const.div (continuous_const.max continuous_id).continuousAt (h₁ h).ne')
  · have := div_nonneg hT (h₁ h).le
    linarith only [this]

lemma errB_continuous (hS : S.Physical v) (h : ℝ) : ContinuousAt S.errB h := by
  have h₁ : 0 < max S.t₀ h := lt_max_of_lt_left hS.t₀_pos
  exact ContinuousAt.comp (f := fun h => max S.t₀ h)
    (hS.continuous.continuousAt (Ioi_mem_nhds h₁))
    (continuous_const.max continuous_id).continuousAt

lemma shape_continuous (hF : F.Valid S v B₀) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ContinuousAt (fun h => F.Φ h x) h := by
  have hC : 0 ≤ F.C := zero_le_one.trans hF.C_ge
  have : LipschitzOnWith ⟨F.C,hC⟩ (fun h => F.Φ h x) (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      have := hF.lipschitz s t x x hs ht
      rw [sub_self,abs_zero,add_zero] at this
      exact this
  exact this.continuousOn.continuousAt (Ici_mem_nhds hh)

theorem slab_event (hS : S.Physical v) (hF : F.Valid S v B₀) {w ε δ C : ℝ} {k : ℕ}
    (hδ : 0 < δ) {T a y u : ℝ} (hT : 1 ≤ T) (hu : 1 ≤ u) :
    ∃ A : Set AxisZ, MeasurableSet A ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
      (∀ X, RegularAxis X → SlabFit X S w F ε δ C k a T y u → X ∈ A) ∧
      ∀ X, RegularAxis X → X ∈ A → CostComparison S w F ε (C+1) k a T y u X := by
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

end TetrominoDeposition.Shells.Costs
