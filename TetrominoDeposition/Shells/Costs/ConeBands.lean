/-
Le Chen. All velocities inside the cone, for durations between L and 2L. Book, Chapter
16. The bands are M 2^i, and the first one takes all smaller velocities.
-/
module

public import TetrominoDeposition.Shells.Costs.BandUpper
public import TetrominoDeposition.Shells.Costs.ShapeFacts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Costs

open Graphical (Counts)
open Variables (Scales kappa)
open Shells.Dual (values phi)
open Tilted (TiltBound)

universe u

variable {S : Scales} {v : ℝ → ℝ}

lemma phi_abs (h : Dual.Standing S v) (x : ℝ) : phi v |x| = phi v x := by
  rcases abs_choice x with e | e
  · rw [e]
  · rw [e]
    unfold phi values
    congr 1
    ext a
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨-p,by simp only [h.kappa_neg]; ring⟩
    · rintro ⟨p,rfl⟩
      exact ⟨-p,by simp only [h.kappa_neg]; ring⟩

lemma u_close (h : Dual.Standing S v) {r r' : ℝ} (hr : 0 < r) (hl : r ≤ r') (hu : r' ≤ 2*r) :
    S.u r ≤ 2*S.u r' := by
  have hr' := hr.trans_le hl
  have hW : S.B r^2 ≤ S.B r'^2 := pow_le_pow_left₀ (h.B_pos hr).le (h.B_mono hr hl) 2
  rw [Dual.u_eq,Dual.u_eq,div_le_iff₀ hr]
  have h₁ : 1 ≤ 2*r/r' := (one_le_div hr').mpr hu
  calc S.B r^2 ≤ S.B r'^2 := hW
    _ ≤ S.B r'^2*(2*r/r') := le_mul_of_one_le_right (sq_nonneg _) h₁
    _ = _ := by ring

/-- The band of a velocity in twice the cone. -/
lemma choose_band (h : Dual.Standing S v) :
    ∃ c r₁ : ℝ, 0 < c ∧ S.t₀ ≤ r₁ ∧ ∀ ρ M L q : ℝ, r₁ ≤ ρ → 1 ≤ M → M*ρ ≤ L → 0 ≤ q →
      q ≤ 2*S.u ρ → BddAbove (values v q) ∧ ∃ i : ℕ, ρ ≤ L/(M*2^i) ∧ q ≤ 4*S.u (L/(M*2^i)) ∧
        M*2^i*S.B (L/(M*2^i)) ≤ L*phi v q/c+M*S.B L := by
  classical
  obtain ⟨c,C,hc,-,he⟩ := (Dual.dualLemmas S v h).1
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp he
  obtain ⟨P₀,r₂,hr₂⟩ := phi_close h (Q := 2) (ξ := 1) (by norm_num) one_pos
  refine ⟨c,max S.t₀ (max r₁ r₂),hc,le_max_left _ _,?_⟩
  intro ρ M L q hρ hM hL hq hqu
  have hρt : S.t₀ ≤ ρ := (le_max_left _ _).trans hρ
  have hρ₁ : r₁ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρ₂ : r₂ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρ₀ : 0 < ρ := h.t₀_pos.trans_le hρt
  have hM₀ : 0 < M := by linarith only [hM]
  have hL₀ : 0 < L := (mul_pos hM₀ hρ₀).trans_le hL
  have hb : BddAbove (values v q) :=
    (hr₂.2.2 ρ q hρ₂ (by rwa [abs_of_nonneg hq])).1
  refine ⟨hb,?_⟩
  -- the last band
  have hx : 1 ≤ L/(M*ρ) := (one_le_div (by positivity)).mpr hL
  obtain ⟨n,hn₁,hn₂⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  have rn : ρ ≤ L/(M*2^n) := by
    rw [le_div_iff₀ (by positivity)] at hn₁ ⊢
    linarith only [hn₁]
  have rn' : L/(M*2^n) ≤ 2*ρ := by
    rw [div_lt_iff₀ (by positivity)] at hn₂
    rw [div_le_iff₀ (by positivity)]
    rw [pow_succ] at hn₂
    linarith only [hn₂]
  have hp : ∃ i, q ≤ 4*S.u (L/(M*2^i)) := by
    refine ⟨n,?_⟩
    have := u_close h hρ₀ rn rn'
    linarith only [hqu,this]
  let i := Nat.find hp
  have hi : q ≤ 4*S.u (L/(M*2^i)) := Nat.find_spec hp
  have hin : i ≤ n := by
    refine Nat.find_min' hp ?_
    have := u_close h hρ₀ rn rn'
    linarith only [hqu,this]
  have hiρ : ρ ≤ L/(M*2^i) := by
    refine rn.trans (div_le_div_of_nonneg_left hL₀.le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hin) hM₀.le
  refine ⟨i,hiρ,hi,?_⟩
  have hφ : 0 ≤ phi v q := Dual.phi_nonneg hb
  have hBL := h.B_pos hL₀
  rcases Nat.eq_zero_or_pos i with h₀ | h₀
  · rw [h₀,pow_zero,mul_one]
    have : S.B (L/M) ≤ S.B L := h.B_mono (by positivity) (div_le_self hL₀.le hM)
    have h₁ := mul_le_mul_of_nonneg_left this hM₀.le
    have h₂ : 0 ≤ L*phi v q/c := by positivity
    linarith only [h₁,h₂]
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
    have hlt := Nat.find_min hp (m := m) (by change m < i; omega)
    have hlt := not_le.mp hlt
    set r := L/(M*2^i) with hr
    have hr₀ : 0 < r := hρ₀.trans_le hiρ
    have e₁ : L/(M*2^m) = 2*r := by
      rw [hr,hm,pow_succ]; field_simp
    rw [e₁] at hlt
    have hu := u_close h hr₀ (by linarith only [hr₀] : r ≤ 2*r) le_rfl
    have hu₀ : 0 < S.u r := by rw [Dual.u_eq]; have := h.B_pos hr₀; positivity
    have hqr : S.u r ≤ q := by
      have : 0 < S.u (2*r) := by linarith only [hu,hu₀]
      linarith only [hu,hlt,this]
    have h₁ := (hr₁ r (hρ₁.trans hiρ)).2.1
    have h₂ := h₁.trans (h.phi_mono hu₀.le hqr hb).2
    have h₃ := mul_le_mul_of_nonneg_left h₂ hL₀.le
    have e₂ : L*(c*S.B r/r) = c*(M*2^i*S.B r) := by
      have : L = M*2^i*r := by rw [hr]; field_simp
      rw [this]; field_simp
    rw [e₂] at h₃
    have h₄ : M*2^i*S.B r ≤ L*phi v q/c := by
      rw [le_div_iff₀ hc]; linarith only [h₃]
    have h₅ : 0 ≤ M*S.B L := by positivity
    linarith only [h₄,h₅]

/-- The sum of the errors over the bands. -/
lemma band_sum {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℝ, 1 ≤ M →
      Summable (fun i : ℕ => Real.exp (-(c*(M*2^i)^ν))) ∧
      ∑' i : ℕ, Real.exp (-(c*(M*2^i)^ν)) ≤ A*Real.exp (-(c*M^ν)) := by
  let δ := (2:ℝ)^ν-1
  have hδ : 0 < δ := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hν)
  have h₀ : Summable fun i : ℕ => Real.exp (-(c*δ*i)) := by
    have := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (mul_pos hc hδ))
    refine this.congr fun n => ?_
    congr 1; ring
  refine ⟨∑' i : ℕ, Real.exp (-(c*δ*i)),
    h₀.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _),fun M hM => ?_⟩
  have hMν : 1 ≤ M^ν := Real.one_le_rpow hM hν.le
  have h₁ : ∀ i : ℕ, Real.exp (-(c*(M*2^i)^ν)) ≤
      Real.exp (-(c*δ*i))*Real.exp (-(c*M^ν)) := fun i => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e₁ : (M*2^i)^ν = M^ν*(1+δ)^i := by
      rw [Real.mul_rpow (by linarith only [hM]) (by positivity)]
      congr 1
      simp only [δ,add_sub_cancel]
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num),mul_comm]
    have h₂ := one_add_mul_le_pow (by linarith only [hδ] : -2 ≤ δ) i
    have h₃ : M^ν+δ*i ≤ (M*2^i)^ν := by
      rw [e₁]
      calc _ ≤ M^ν*(1+i*δ) := by
            have : δ*i ≤ M^ν*(δ*i) := le_mul_of_one_le_left (by positivity) hMν
            linarith only [this]
        _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by linarith only [hMν])
    have h₄ := mul_le_mul_of_nonneg_left h₃ hc.le
    linarith only [h₄]
  have h₂ := h₀.mul_right (Real.exp (-(c*M^ν)))
  have h₃ := Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) h₁ h₂
  exact ⟨h₃,(h₃.tsum_le_tsum h₁ h₂).trans (le_of_eq tsum_mul_right)⟩

lemma union_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} {b : ℕ → ℝ} (hb : Summable b) (h₀ : ∀ i, 0 ≤ b i)
    (hE : ∀ i, P.real (E i) ≤ b i) : P.real (⋃ i, E i) ≤ ∑' i, b i := by
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg h₀) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg h₀ hb]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k))]
  exact ENNReal.ofReal_le_ofReal (hE k)

section Bands

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}

theorem cone_lower (h : Dual.Standing S v) (hT : TiltBound.{u} α S v)
    (hm : MarkedClocks α P N B)
    (hj : ShortJoin (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S.B (v 0))
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ ρ M L e z : ℝ, r₀ ≤ ρ → M₀ ≤ M → M*ρ ≤ L →
        (P.prod P).real {w | ¬ ∀ (a b : Layer) (p : History), IsLayer none a → IsLayer none b →
          e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
          p.Across (Prod.map (Cell.stored N B) (Cell.stored N B) w) none a b →
          (|(p.start:ℝ)-z| ≤ D*S.B L^2 ∨ |(p.finish:ℝ)-z| ≤ D*S.B L^2) →
          |(p.displacement:ℝ)| ≤ 2*S.u ρ*(time b-time a) →
          (1-ε)*((time b-time a)*phi v (p.displacement/(time b-time a)))-C*M*S.B L ≤
            p.cost (v 0)} ≤ C*Real.exp (-(c*M^ν)) := by
  classical
  obtain ⟨c₀,r₁,hc₀,hr₁,hband⟩ := choose_band h
  let ξ := ε*c₀
  have hξ : 0 < ξ := by positivity
  obtain ⟨C,c,ν,M₀,r₀,hC,hc,hν,hM₀,hr₀,hlow⟩ := band_lower h hT hm hj (Q := D+8) (ξ := ξ)
    (by positivity) hξ
  obtain ⟨A,hA,hsum⟩ := band_sum hc hν
  refine ⟨max (C*A) ξ,c,ν,M₀,max r₀ r₁,by positivity,hc,hν,hM₀,
    hr₀.trans (le_max_left _ _),?_⟩
  intro ρ M L e z hρ hM hL
  have hρ₀ := (le_max_left _ _).trans hρ
  have hρ₁ := (le_max_right _ _).trans hρ
  have hρp : 0 < ρ := h.t₀_pos.trans_le (hr₀.trans hρ₀)
  have hM₁ : 1 ≤ M := hM₀.trans hM
  have hMp : 0 < M := by linarith only [hM₁]
  have hLp : 0 < L := (mul_pos hMp hρp).trans_le hL
  let m : ℕ → ℝ := fun i => M*2^i
  have hmM : ∀ i, M ≤ m i := fun i =>
    le_mul_of_one_le_right hMp.le (one_le_pow₀ (by norm_num))
  have hmp : ∀ i, 0 < m i := fun i => hMp.trans_le (hmM i)
  let f := Prod.map (Cell.stored N B) (Cell.stored N B)
  let bad : ℕ → Set (Ω × Ω) := fun i => {w | ¬ ∀ (a b : Layer) (p : History),
    IsLayer none a → IsLayer none b →
    e ≤ time a → time a ≤ e+m i*(L/m i) → m i*(L/m i) ≤ time b-time a →
    time b-time a ≤ 2*(m i*(L/m i)) → p.Across (f w) none a b →
    |(p.start:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 → |(p.displacement:ℝ)| ≤ (D+8)*m i*S.B (L/m i)^2 →
    (time b-time a)*phi v (p.displacement/(time b-time a))-ξ*m i*S.B (L/m i) ≤ p.cost (v 0)}
  let E : ℕ → Set (Ω × Ω) := fun i => if ρ ≤ L/m i then bad i else ∅
  have hE : ∀ i, (P.prod P).real (E i) ≤ C*Real.exp (-(c*(M*2^i)^ν)) := fun i => by
    simp only [E]
    split_ifs with hi
    · exact hlow (m i) (L/m i) e z (hM.trans (hmM i)) (hρ₀.trans hi)
    · rw [measureReal_empty]; positivity
  obtain ⟨hs₁,hs₂⟩ := hsum M hM₁
  have incl : {w | ¬ ∀ (a b : Layer) (p : History), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
      p.Across (f w) none a b →
      (|(p.start:ℝ)-z| ≤ D*S.B L^2 ∨ |(p.finish:ℝ)-z| ≤ D*S.B L^2) →
      |(p.displacement:ℝ)| ≤ 2*S.u ρ*(time b-time a) →
      (1-ε)*((time b-time a)*phi v (p.displacement/(time b-time a)))-max (C*A) ξ*M*S.B L ≤
        p.cost (v 0)} ⊆ ⋃ i, E i := by
    intro w hw
    by_contra hn
    refine hw fun a b p ha hb t₁ t₂ t₃ t₄ hp hx hd => ?_
    set t := time b-time a
    have ht : 0 < t := hLp.trans_le t₃
    let q := |(p.displacement:ℝ)/t|
    have hqe : q = |(p.displacement:ℝ)|/t := by simp only [q]; rw [abs_div,abs_of_pos ht]
    have hq : q ≤ 2*S.u ρ := by rw [hqe,div_le_iff₀ ht]; exact hd
    obtain ⟨hbd,i,hi₁,hi₂,hi₃⟩ := hband ρ M L q hρ₁ hM₁ hL (abs_nonneg _) hq
    have hr : 0 < L/m i := div_pos hLp (hmp i)
    have hmL : m i*(L/m i) = L := by have := (hmp i).ne'; field_simp
    have hWr : 0 < S.B (L/m i)^2 := pow_pos (h.B_pos hr) 2
    have hWL : S.B L^2 ≤ m i*S.B (L/m i)^2 := by
      have := h.physical.upperWidth (hr₀.trans (hρ₀.trans hi₁))
        (div_le_self hLp.le (hM₁.trans (hmM i)))
      rwa [show L/(L/m i) = m i by have := (hmp i).ne'; field_simp] at this
    have hdis : |(p.displacement:ℝ)| ≤ 8*m i*S.B (L/m i)^2 := by
      have h₁ : |(p.displacement:ℝ)| = q*t := by rw [hqe]; field_simp
      rw [h₁]
      have hu₀ : 0 ≤ S.u (L/m i) := by rw [Dual.u_eq]; positivity
      calc q*t ≤ 4*S.u (L/m i)*(2*L) := mul_le_mul hi₂ t₄ ht.le (by positivity)
        _ = 8*(S.B (L/m i)^2/(L/m i))*(m i*(L/m i)) := by rw [hmL,Dual.u_eq]; ring
        _ = _ := by field_simp
    have hDW := mul_le_mul_of_nonneg_left hWL hD.le
    have hmW : 0 < m i*S.B (L/m i)^2 := mul_pos (hmp i) hWr
    have hst : |(p.start:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 := by
      rcases hx with hx | hx
      · linarith only [hx,hDW,hmW]
      · have e₁ : (p.start:ℝ)-z = (p.finish-z)-p.displacement := by
          simp only [History.displacement]; push_cast; ring
        rw [e₁]
        exact (abs_sub _ _).trans (by linarith only [hx,hDW,hdis])
    have g : w ∉ E i := fun hh => hn (mem_iUnion.mpr ⟨i,hh⟩)
    simp only [E,ite_eq_left (show ρ ≤ L/m i from hi₁)] at g
    have g := not_not.mp g a b p ha hb t₁ (by rwa [hmL]) (by rwa [hmL]) (by rwa [hmL]) hp hst
      (hdis.trans (by have := mul_pos hD hmW; linarith only [this]))
    have hφ : 0 ≤ phi v q := Dual.phi_nonneg hbd
    have hqφ : phi v (p.displacement/t) = phi v q := (phi_abs h _).symm
    change t*phi v (p.displacement/t)-_ ≤ _ at g
    rw [hqφ] at g ⊢
    have h₁ : ξ*m i*S.B (L/m i) ≤ ε*(t*phi v q)+ξ*M*S.B L := by
      have h₂ := mul_le_mul_of_nonneg_left hi₃ hξ.le
      have h₃ : ξ*(L*phi v q/c₀) = ε*(L*phi v q) := by simp only [ξ]; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t₃ hφ) hε.le
      have h₅ : ξ*(m i*S.B (L/m i)) ≤ ξ*(L*phi v q/c₀+M*S.B L) := h₂
      linarith only [h₅,h₃,h₄]
    have h₂ : ξ*M*S.B L ≤ max (C*A) ξ*M*S.B L := by
      have := h.B_pos hLp
      gcongr
      exact le_max_right _ _
    linarith only [g,h₁,h₂]
  calc _ ≤ (P.prod P).real (⋃ i, E i) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑' i : ℕ, C*Real.exp (-(c*(M*2^i)^ν)) :=
        union_sum (hs₁.mul_left C) (fun _ => by positivity) hE
    _ = C*∑' i : ℕ, Real.exp (-(c*(M*2^i)^ν)) := tsum_mul_left
    _ ≤ C*(A*Real.exp (-(c*M^ν))) := mul_le_mul_of_nonneg_left hs₂ hC.le
    _ = C*A*Real.exp (-(c*M^ν)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem cone_upper (shift : AxisShift.{u}) (joins : Ring.Joins.{u}) (hα : 0 < (α:ℝ))
    (h : Dual.Standing S v) (hv : Cell.CommonVelocityOn.{u} α v)
    (hF : Cell.FixedTailBounds.{u} α v S.B) (hML : Tilted.MeanLimit.{u} α S v)
    (hdir : Ring.Join.Directions.{u} α (v 0) S.B) (hm : MarkedClocks α P N B)
    (hj : ShortJoin (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S.B (v 0))
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    ∃ C c ν M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ν ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
      ∀ ρ M L e z : ℝ, r₀ ≤ ρ → M₀ ≤ M → M*ρ ≤ L →
        (P.prod P).real {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
          e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
          (|(x:ℝ)-z| ≤ D*S.B L^2 ∨ |(y:ℝ)-z| ≤ D*S.B L^2) →
          |(y:ℝ)-x| ≤ 2*S.u ρ*(time b-time a) →
          Connected (Prod.map (Cell.stored N B) (Cell.stored N B) w) (v 0) a b x y
            ((1+ε)*((time b-time a)*phi v (((y:ℝ)-x)/(time b-time a)))+C*M*S.B L)} ≤
              C*Real.exp (-(c*M^ν)) := by
  classical
  obtain ⟨c₀,r₁,hc₀,hr₁,hband⟩ := choose_band h
  let ξ := ε*c₀
  have hξ : 0 < ξ := by positivity
  obtain ⟨C,c,ν,M₀,r₀,hC,hc,hν,hM₀,hr₀,hup⟩ := band_upper shift joins hα h hv hF hML hdir hm hj
    (Q := D+8) (ξ := ξ) (by positivity) hξ
  obtain ⟨A,hA,hsum⟩ := band_sum hc hν
  refine ⟨max (C*A) ξ,c,ν,M₀,max r₀ r₁,by positivity,hc,hν,hM₀,
    hr₀.trans (le_max_left _ _),?_⟩
  intro ρ M L e z hρ hM hL
  have hρ₀ := (le_max_left _ _).trans hρ
  have hρ₁ := (le_max_right _ _).trans hρ
  have hρp : 0 < ρ := h.t₀_pos.trans_le (hr₀.trans hρ₀)
  have hM₁ : 1 ≤ M := hM₀.trans hM
  have hMp : 0 < M := by linarith only [hM₁]
  have hLp : 0 < L := (mul_pos hMp hρp).trans_le hL
  let m : ℕ → ℝ := fun i => M*2^i
  have hmM : ∀ i, M ≤ m i := fun i =>
    le_mul_of_one_le_right hMp.le (one_le_pow₀ (by norm_num))
  have hmp : ∀ i, 0 < m i := fun i => hMp.trans_le (hmM i)
  let f := Prod.map (Cell.stored N B) (Cell.stored N B)
  let bad : ℕ → Set (Ω × Ω) := fun i => {w | ¬ ∀ (a b : Layer) (x y : ℤ),
    IsLayer none a → IsLayer none b →
    e ≤ time a → time a ≤ e+m i*(L/m i) → m i*(L/m i) ≤ time b-time a →
    time b-time a ≤ 2*(m i*(L/m i)) →
    |(x:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 → |(y:ℝ)-x| ≤ (D+8)*m i*S.B (L/m i)^2 →
    Connected (f w) (v 0) a b x y ((time b-time a)*phi v (((y:ℝ)-x)/(time b-time a))+
      ξ*m i*S.B (L/m i))}
  let E : ℕ → Set (Ω × Ω) := fun i => if ρ ≤ L/m i then bad i else ∅
  have hE : ∀ i, (P.prod P).real (E i) ≤ C*Real.exp (-(c*(M*2^i)^ν)) := fun i => by
    simp only [E]
    split_ifs with hi
    · exact hup (m i) (L/m i) e z (hM.trans (hmM i)) (hρ₀.trans hi)
    · rw [measureReal_empty]; positivity
  obtain ⟨hs₁,hs₂⟩ := hsum M hM₁
  have incl : {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
      (|(x:ℝ)-z| ≤ D*S.B L^2 ∨ |(y:ℝ)-z| ≤ D*S.B L^2) →
      |(y:ℝ)-x| ≤ 2*S.u ρ*(time b-time a) →
      Connected (f w) (v 0) a b x y
        ((1+ε)*((time b-time a)*phi v (((y:ℝ)-x)/(time b-time a)))+max (C*A) ξ*M*S.B L)} ⊆
      ⋃ i, E i := by
    intro w hw
    by_contra hn
    refine hw fun a b x y ha hb t₁ t₂ t₃ t₄ hx hd => ?_
    set t := time b-time a
    have ht : 0 < t := hLp.trans_le t₃
    let q := |((y:ℝ)-x)/t|
    have hqe : q = |(y:ℝ)-x|/t := by simp only [q]; rw [abs_div,abs_of_pos ht]
    have hq : q ≤ 2*S.u ρ := by rw [hqe,div_le_iff₀ ht]; exact hd
    obtain ⟨hbd,i,hi₁,hi₂,hi₃⟩ := hband ρ M L q hρ₁ hM₁ hL (abs_nonneg _) hq
    have hr : 0 < L/m i := div_pos hLp (hmp i)
    have hmL : m i*(L/m i) = L := by have := (hmp i).ne'; field_simp
    have hWr : 0 < S.B (L/m i)^2 := pow_pos (h.B_pos hr) 2
    have hWL : S.B L^2 ≤ m i*S.B (L/m i)^2 := by
      have := h.physical.upperWidth (hr₀.trans (hρ₀.trans hi₁))
        (div_le_self hLp.le (hM₁.trans (hmM i)))
      rwa [show L/(L/m i) = m i by have := (hmp i).ne'; field_simp] at this
    have hdis : |(y:ℝ)-x| ≤ 8*m i*S.B (L/m i)^2 := by
      have h₁ : |(y:ℝ)-x| = q*t := by rw [hqe]; field_simp
      rw [h₁]
      have hu₀ : 0 ≤ S.u (L/m i) := by rw [Dual.u_eq]; positivity
      calc q*t ≤ 4*S.u (L/m i)*(2*L) := mul_le_mul hi₂ t₄ ht.le (by positivity)
        _ = 8*(S.B (L/m i)^2/(L/m i))*(m i*(L/m i)) := by rw [hmL,Dual.u_eq]; ring
        _ = _ := by field_simp
    have hDW := mul_le_mul_of_nonneg_left hWL hD.le
    have hmW : 0 < m i*S.B (L/m i)^2 := mul_pos (hmp i) hWr
    have hst : |(x:ℝ)-z| ≤ (D+8)*m i*S.B (L/m i)^2 := by
      rcases hx with hx | hx
      · linarith only [hx,hDW,hmW]
      · have e₁ : (x:ℝ)-z = (y-z)-(y-x) := by ring
        rw [e₁]
        exact (abs_sub _ _).trans (by linarith only [hx,hDW,hdis])
    have g : w ∉ E i := fun hh => hn (mem_iUnion.mpr ⟨i,hh⟩)
    simp only [E,ite_eq_left (show ρ ≤ L/m i from hi₁)] at g
    obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := not_not.mp g a b x y ha hb t₁ (by rwa [hmL]) (by rwa [hmL])
      (by rwa [hmL]) hst (hdis.trans (by have := mul_pos hD hmW; linarith only [this]))
    refine ⟨o,ho,ho₁,ho₂,ho₃.trans ?_⟩
    have hφ : 0 ≤ phi v q := Dual.phi_nonneg hbd
    have hqφ : phi v (((y:ℝ)-x)/t) = phi v q := (phi_abs h _).symm
    change t*phi v (((y:ℝ)-x)/t)+_ ≤ _
    rw [hqφ]
    have h₁ : ξ*m i*S.B (L/m i) ≤ ε*(t*phi v q)+ξ*M*S.B L := by
      have h₂ := mul_le_mul_of_nonneg_left hi₃ hξ.le
      have h₃ : ξ*(L*phi v q/c₀) = ε*(L*phi v q) := by simp only [ξ]; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t₃ hφ) hε.le
      have h₅ : ξ*(m i*S.B (L/m i)) ≤ ξ*(L*phi v q/c₀+M*S.B L) := h₂
      linarith only [h₅,h₃,h₄]
    have h₂ : ξ*M*S.B L ≤ max (C*A) ξ*M*S.B L := by
      have := h.B_pos hLp
      gcongr
      exact le_max_right _ _
    linarith only [h₁,h₂]
  calc _ ≤ (P.prod P).real (⋃ i, E i) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑' i : ℕ, C*Real.exp (-(c*(M*2^i)^ν)) :=
        union_sum (hs₁.mul_left C) (fun _ => by positivity) hE
    _ = C*∑' i : ℕ, Real.exp (-(c*(M*2^i)^ν)) := tsum_mul_left
    _ ≤ C*(A*Real.exp (-(c*M^ν))) := mul_le_mul_of_nonneg_left hs₂ hC.le
    _ = C*A*Real.exp (-(c*M^ν)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end Bands

end TetrominoDeposition.Shells.Costs
