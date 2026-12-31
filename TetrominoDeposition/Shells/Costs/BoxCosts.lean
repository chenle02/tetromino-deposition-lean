/-
Le Chen. H08: both cost bounds for the times and sites of one box, with a tail parameter y.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Costs.ConeBands
public import TetrominoDeposition.Shells.Costs.Steep

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Costs

open Cell (AxisZ)
open Graphical (Counts)
open Variables (Scales Shape kappa)
open Shells.Dual (values phi)
open Tilted (TiltBound)

universe u

/-- Both bounds for one pair of layers and one pair of sites. The cone of the
upper bound has a margin δ, and b is the additive error. -/
def PairFit (X : AxisZ) (w : ℝ) (F : Shape) (ε δ b s : ℝ) (c d : Layer) (i j : ℤ) : Prop :=
  (∀ p, Endpoints X none c d i j p →
    (1-ε)*F.Φ (time d-time c) ((j:ℝ)-i)-b ≤ p.cost w) ∧
  (|(j:ℝ)-i| ≤ (1+δ)*F.q*(time d-time c) → s ≤ time d-time c →
    Connected X w c d i j ((1+ε)*F.Φ (time d-time c) ((j:ℝ)-i)+b))

def BoxFit (X : AxisZ) (S : Scales) (w : ℝ) (F : Shape) (ε δ C : ℝ) (k : ℕ)
    (L e z y : ℝ) : Prop :=
  ∀ c d, IsLayer none c → IsLayer none d → e ≤ time c → time c ≤ e+L →
    time c < time d → (L ≤ time d-time c ∨ L = 1) → time d-time c ≤ 2*L →
    ∀ i j : ℤ, (|(i:ℝ)-z| ≤ S.B L^2 ∨ |(j:ℝ)-z| ≤ S.B L^2) →
      PairFit X w F ε δ (C*S.B L*y^k) (C*y^k) c d i j

/-- A power of the tail parameter that beats a stretched exponential. -/
lemma tail_power {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (M₀ : ℝ) :
    ∃ (A : ℝ) (k : ℕ), 1 ≤ A ∧ M₀ ≤ A ∧ 1 ≤ k ∧ ∀ y : ℝ, 1 ≤ y → y ≤ c*(A*y^k)^ν := by
  obtain ⟨k₀,hk₀⟩ := exists_nat_ge (1/ν)
  let A := max 1 (max M₀ ((1/c)^(1/ν)))
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A,k₀+1,hA,(le_max_left _ _).trans (le_max_right _ _),by omega,fun y hy => ?_⟩
  have h₁ : 1/c ≤ A^ν := by
    have := Real.rpow_le_rpow (by positivity)
      ((le_max_right M₀ ((1/c)^(1/ν))).trans (le_max_right 1 _)) hν.le
    rwa [← Real.rpow_mul (by positivity),one_div_mul_cancel hν.ne',Real.rpow_one] at this
  have h₂ : y ≤ (y^(k₀+1))^ν := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith only [hy])]
    refine Real.self_le_rpow_of_one_le hy ?_
    have := (div_le_iff₀ hν).mp hk₀
    push_cast
    linarith only [this,hν]
  rw [Real.mul_rpow (by linarith only [hA]) (by positivity)]
  have h₃ : 1 ≤ c*A^ν := by
    have := mul_le_mul_of_nonneg_left h₁ hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  calc y = 1*y := (one_mul y).symm
    _ ≤ c*A^ν*(y^(k₀+1))^ν := mul_le_mul h₃ h₂ (by linarith only [hy]) (by linarith only [h₃])
    _ = _ := by ring

variable {S : Scales} {v : ℝ → ℝ} {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}

theorem box_costs (shift : AxisShift.{u}) (joins : Ring.Joins.{u}) (hα : 0 < (α:ℝ))
    (h : Dual.Standing S v) (hv : Cell.CommonVelocityOn.{u} α v)
    (hF : Cell.FixedTailBounds.{u} α v S.B) (hML : Tilted.MeanLimit.{u} α S v)
    (hT : TiltBound.{u} α S v)
    (hdir : Ring.Join.Directions.{u} α (v 0) S.B) (hm : MarkedClocks α P N B)
    (hj : ShortJoin (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B)) S.B (v 0))
    {ε P₀ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hP : 0 < P₀) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ S.t₀ ≤ r₀ ∧ ∀ (F : Shape) (B₀ ρ : ℝ), r₀ ≤ ρ → F.Valid S v B₀ →
      F.q = S.u ρ → F.slope ≤ P₀/S.B ρ →
      (∀ p, p*F.q-kappa v p ≤ F.slope*F.q-kappa v F.slope) →
      ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧ ∀ L e z y : ℝ, 1 ≤ L → 1 ≤ y →
        (P.prod P).real {w | ¬ BoxFit (Prod.map (Cell.stored N B) (Cell.stored N B) w)
          S (v 0) F ε δ C k L e z y} ≤ C*Real.exp (-y) := by
  classical
  obtain ⟨c₀,C₀,hc₀,-,he⟩ := (Dual.dualLemmas S v h).1
  obtain ⟨r₁,hr₁⟩ := eventually_atTop.mp he
  obtain ⟨δ,r₂,hδ,hδ₁,hr₂,hmar⟩ := shape_margin h (ε := ε/3) (by positivity)
  obtain ⟨C₁,c₁,ν₁,M₁,r₃,hC₁,hc₁,hν₁,hM₁,hr₃,hlow⟩ := cone_lower h hT hm hj (D := 1) (ε := ε)
    one_pos hε
  obtain ⟨C₂,c₂,ν₂,M₂,r₄,hC₂,hc₂,hν₂,hM₂,hr₄,hup⟩ := cone_upper shift joins hα h hv hF hML hdir
    hm hj (D := 1) (ε := ε/3) one_pos (by positivity)
  obtain ⟨r₅,hr₅,hst⟩ := steep hα h hF hT (D := 1) (P₀ := P₀) (ξ := ε*c₀/3) one_pos hP
    (by positivity)
  obtain ⟨C₄,r₆,hC₄,hr₆,hfree⟩ := either_layers hα h.physical hF (D := 1) (P₀ := P₀)
    zero_le_one hP.le
  obtain ⟨A₁,k₁,hA₁,hMA₁,hk₁,ht₁⟩ := tail_power hc₁ hν₁ M₁
  obtain ⟨A₂,k₂,hA₂,hMA₂,hk₂,ht₂⟩ := tail_power hc₂ hν₂ M₂
  refine ⟨δ,max r₁ (max r₂ (max r₃ (max r₄ (max r₅ r₆)))),hδ,
    hr₂.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro F B₀ ρ hρ hV hq hsl hmax
  simp only [max_le_iff] at hρ
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := hρ
  have hρt : S.t₀ ≤ ρ := hr₂.trans g₂
  have hρ₀ : 0 < ρ := h.t₀_pos.trans_le hρt
  have hρ₁ : 1 ≤ ρ := h.physical.t₀_ge.trans hρt
  have hB := h.B_pos hρ₀
  have hB₁ := h.B_pos one_pos
  have hs₀ := hV.slope_pos
  have hsP : F.slope*S.B ρ ≤ P₀ := (le_div_iff₀ hB).mp hsl
  obtain ⟨C₃,c₃,M₃,hC₃,hc₃,hM₃,hsteep⟩ := hst ρ F.slope g₅ hs₀.le hsP
  let k := k₁+k₂+1
  let A := ρ*(A₁+A₂+M₃+1/c₃+1)
  have hA : 0 < A := by positivity
  have hρA : 2*ρ ≤ A := by
    have : 0 ≤ ρ*(A₁+M₃+1/c₃) := by positivity
    have h₂ := mul_le_mul_of_nonneg_left hA₂ hρ₀.le
    simp only [A]; linarith only [this,h₂]
  let G := C₄*(3*A/ρ+1)*S.B ρ+6*|v 0| * A
  have hG : 0 ≤ G := by positivity
  let C := 1+2*A+G/S.B 1+C₁*A₁+C₂*A₂+C₁+C₂+C₃+C₄
  have hGB : 0 ≤ G/S.B 1 := by positivity
  have hCA : 0 < C₁*A₁ := by positivity
  have hCA' : 0 < C₂*A₂ := by positivity
  have hC : 1 ≤ C := by simp only [C]; linarith only [hA,hGB,hCA,hCA',hC₁,hC₂,hC₃,hC₄]
  refine ⟨C,k,hC,by omega,fun L e z y hL hy => ?_⟩
  have hL₀ : 0 < L := by linarith only [hL]
  have hBL := h.B_pos hL₀
  have hB₁L : S.B 1 ≤ S.B L := h.B_mono one_pos hL
  have hy₀ : 0 < y := by linarith only [hy]
  have hyk : 1 ≤ y^k := one_le_pow₀ hy
  have hyk₁ : y^k₁ ≤ y^k := pow_le_pow_right₀ hy (by omega)
  have hyk₂ : y^k₂ ≤ y^k := pow_le_pow_right₀ hy (by omega)
  have hyk₃ : y ≤ y^k := le_self_pow₀ hy (by omega)
  let f := Prod.map (Cell.stored N B) (Cell.stored N B)
  rcases le_or_gt (A*y^k) L with hlarge | hsmall
  · -- long durations
    have hAy : ρ*(A₁*y^k₁+A₂*y^k₂+M₃+y/c₃) ≤ L := by
      refine le_trans ?_ hlarge
      have e₁ := mul_le_mul_of_nonneg_left hyk₁ (by linarith only [hA₁] : 0 ≤ A₁)
      have e₂ := mul_le_mul_of_nonneg_left hyk₂ (by linarith only [hA₂] : 0 ≤ A₂)
      have e₃ := mul_le_mul_of_nonneg_left hyk (by linarith only [hM₃] : 0 ≤ M₃)
      have e₄ : y/c₃ ≤ 1/c₃*y^k := by
        rw [div_eq_mul_one_div,mul_comm]
        exact mul_le_mul_of_nonneg_left hyk₃ (by positivity)
      simp only [A]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hρ₀.le
      have e₅ : 0 < y^k := by positivity
      linarith only [e₁,e₂,e₃,e₄,e₅]
    let m₁ := A₁*y^k₁
    let m₂ := A₂*y^k₂
    have hm₁ : 0 < m₁ := by positivity
    have hm₂ : 0 < m₂ := by positivity
    have hy₃ : 0 < y/c₃ := by positivity
    have hM₃' : 0 < M₃ := by linarith only [hM₃]
    have z₁ : m₁*ρ ≤ L := by
      have : 0 ≤ ρ*(m₂+M₃+y/c₃) := by positivity
      linarith only [hAy,this]
    have z₂ : m₂*ρ ≤ L := by
      have : 0 ≤ ρ*(m₁+M₃+y/c₃) := by positivity
      linarith only [hAy,this]
    let K := 3*L/ρ
    have hKρ : K*ρ = 3*L := by simp only [K]; field_simp
    have z₃ : M₃+y/c₃ ≤ K := by
      refine le_of_mul_le_mul_right ?_ hρ₀
      rw [hKρ]
      have : 0 ≤ ρ*(m₁+m₂) := by positivity
      linarith only [hAy,this,hL₀]
    have hρL : ρ ≤ L := by
      have := mul_le_mul_of_nonneg_left hyk hA.le
      linarith only [hlarge,this,hρA,hρ₀]
    have hL₂ : 1 < L := by
      have := mul_le_mul_of_nonneg_left hyk hA.le
      linarith only [hlarge,this,hρA,hρ₁]
    have hWK : S.B L^2 ≤ K*S.B ρ^2 := by
      have := h.physical.upperWidth hρt hρL
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact div_le_div_of_nonneg_right (by linarith only [hL₀]) hρ₀.le
    let E₁ : Set (Ω × Ω) := {w | ¬ ∀ (a b : Layer) (p : History), IsLayer none a →
      IsLayer none b → e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
      p.Across (f w) none a b → (|(p.start:ℝ)-z| ≤ 1*S.B L^2 ∨ |(p.finish:ℝ)-z| ≤ 1*S.B L^2) →
      |(p.displacement:ℝ)| ≤ 2*S.u ρ*(time b-time a) →
      (1-ε)*((time b-time a)*phi v (p.displacement/(time b-time a)))-C₁*m₁*S.B L ≤ p.cost (v 0)}
    let E₂ : Set (Ω × Ω) := {w | ¬ ∀ (a b : Layer) (x y : ℤ), IsLayer none a → IsLayer none b →
      e ≤ time a → time a ≤ e+L → L ≤ time b-time a → time b-time a ≤ 2*L →
      (|(x:ℝ)-z| ≤ 1*S.B L^2 ∨ |(y:ℝ)-z| ≤ 1*S.B L^2) →
      |(y:ℝ)-x| ≤ 2*S.u ρ*(time b-time a) →
      Connected (f w) (v 0) a b x y
        ((1+ε/3)*((time b-time a)*phi v (((y:ℝ)-x)/(time b-time a)))+C₂*m₂*S.B L)}
    let E₃ : Set (Ω × Ω) := {w | ¬ ∀ (a b : Layer) (q : History), IsLayer none a →
      IsLayer none b → e ≤ time a → time b ≤ e+K*ρ → q.Across (f w) none a b →
      (|(q.start:ℝ)-z| ≤ 1*K*S.B ρ^2 ∨ |(q.finish:ℝ)-z| ≤ 1*K*S.B ρ^2) →
      F.slope*|(q.displacement:ℝ)|-(time b-time a)*kappa v F.slope-ε*c₀/3*K*S.B ρ ≤ q.cost (v 0)}
    have q₁ : (P.prod P).real E₁ ≤ C₁*Real.exp (-y) := by
      refine (hlow ρ m₁ L e z g₃ ?_ z₁).trans ?_
      · exact hMA₁.trans (le_mul_of_one_le_right (by linarith only [hA₁]) (one_le_pow₀ hy))
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (ht₁ y hy))) hC₁.le
    have q₂ : (P.prod P).real E₂ ≤ C₂*Real.exp (-y) := by
      refine (hup ρ m₂ L e z g₄ ?_ z₂).trans ?_
      · exact hMA₂.trans (le_mul_of_one_le_right (by linarith only [hA₂]) (one_le_pow₀ hy))
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (ht₂ y hy))) hC₂.le
    have q₃ : (P.prod P).real E₃ ≤ C₃*Real.exp (-y) := by
      refine (hsteep Ω P N B hm K e z (by linarith only [z₃,hy₃])).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC₃.le
      have : y/c₃ ≤ K := by linarith only [z₃,hM₃']
      rwa [div_le_iff₀' hc₃] at this
    have incl : {w | ¬ BoxFit (f w) S (v 0) F ε δ C k L e z y} ⊆ (E₁ ∪ E₂) ∪ E₃ := by
      intro w hw
      by_contra hn
      simp only [mem_union,not_or] at hn
      obtain ⟨⟨n₁,n₂⟩,n₃⟩ := hn
      have n₁ := not_not.mp n₁
      have n₂ := not_not.mp n₂
      have n₃ := not_not.mp n₃
      refine hw fun a b ha hb t₁ t₂ t₃ t₄ t₅ i j hij => ?_
      have t₄ : L ≤ time b-time a := t₄.resolve_right (by linarith only [hL₂])
      set t := time b-time a
      have ht : 0 < t := hL₀.trans_le t₄
      have hΦ := hV.nonneg t ((j:ℝ)-i) ht.le
      have b₁ : C₁*m₁*S.B L ≤ C*S.B L*y^k := by
        have e₁ := mul_le_mul_of_nonneg_left hyk₁ hCA.le
        have e₂ : C₁*A₁*y^k ≤ C*y^k := mul_le_mul_of_nonneg_right (by
          simp only [C]; linarith only [hA,hGB,hCA',hC₁,hC₂,hC₃,hC₄]) (by positivity)
        have e₃ : C₁*m₁ ≤ C*y^k := by simp only [m₁]; linarith only [e₁,e₂]
        have := mul_le_mul_of_nonneg_right e₃ hBL.le
        linarith only [this]
      have b₂ : C₂*m₂*S.B L ≤ C*S.B L*y^k := by
        have e₁ := mul_le_mul_of_nonneg_left hyk₂ hCA'.le
        have e₂ : C₂*A₂*y^k ≤ C*y^k := mul_le_mul_of_nonneg_right (by
          simp only [C]; linarith only [hA,hGB,hCA,hC₁,hC₂,hC₃,hC₄]) (by positivity)
        have e₃ : C₂*m₂ ≤ C*y^k := by simp only [m₂]; linarith only [e₁,e₂]
        have := mul_le_mul_of_nonneg_right e₃ hBL.le
        linarith only [this]
      have hqu : 0 < S.u ρ := hq ▸ hV.q_pos
      constructor
      · rintro p ⟨hp,hs,hf⟩
        have hdp : (p.displacement:ℝ) = (j:ℝ)-i := by
          simp only [History.displacement,hs,hf]; push_cast; ring
        rcases le_or_gt |(j:ℝ)-i| (F.q*t) with hin | hout
        · have g := n₁ a b p ha hb t₁ t₂ t₄ t₅ hp (by rwa [hs,hf,one_mul]) (by
            rw [hdp]; rw [hq] at hin
            have := mul_pos hqu ht
            change _ ≤ 2*S.u ρ*t
            linarith only [hin,this])
          rw [hdp] at g
          rw [(shape_cone hV ht hin).2]
          change (1-ε)*(t*phi v (((j:ℝ)-i)/t))-_ ≤ _ at g
          linarith only [g,b₁]
        · have g := n₃ a b p ha hb t₁ (by
            rw [hKρ]; have : time b = time a+t := by simp only [t]; ring
            linarith only [this,t₂,t₅]) hp (by
              rw [hs,hf,one_mul]; exact hij.imp (·.trans hWK) (·.trans hWK))
          rw [hdp] at g
          change F.slope*|(j:ℝ)-i|-t*kappa v F.slope-_ ≤ _ at g
          have u₁ := shape_beyond h hV hmax ht.le hout.le
          have u₂ := shape_edge hV ht hout.le hmax h
          have u₃ := (hr₁ ρ g₁).2.1
          rw [← hq] at u₃
          have u₄ : ε*c₀/3*K*S.B ρ ≤ ε*F.Φ t ((j:ℝ)-i) := by
            have w₁ := mul_le_mul_of_nonneg_left u₃ hL₀.le
            have w₂ := mul_le_mul_of_nonneg_right t₄
              (le_trans (by positivity : 0 ≤ c₀*S.B ρ/ρ) u₃)
            have w₃ := mul_le_mul_of_nonneg_left ((w₁.trans w₂).trans u₂) hε.le
            have w₄ : ε*c₀/3*K*S.B ρ = ε*(L*(c₀*S.B ρ/ρ)) := by simp only [K]; field_simp
            rw [w₄]; exact w₃
          have u₅ : 0 ≤ C*S.B L*y^k := by positivity
          linarith only [g,u₁,u₄,u₅]
      · intro hcone _
        have hc₂ : |(j:ℝ)-i| ≤ 2*S.u ρ*t := by
          refine hcone.trans ?_
          rw [hq]
          have := mul_le_mul_of_nonneg_right hδ₁ (mul_pos hqu ht).le
          change (1+δ)*S.u ρ*t ≤ _
          linarith only [this]
        obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := n₂ a b i j ha hb t₁ t₂ t₄ t₅ (by simpa only [one_mul] using hij) hc₂
        refine ⟨o,ho,ho₁,ho₂,ho₃.trans ?_⟩
        have u₁ := hmar F B₀ ρ g₂ hV hq hmax t ((j:ℝ)-i) ht hcone
        have u₂ := mul_le_mul_of_nonneg_left u₁ (by positivity : 0 ≤ 1+ε/3)
        have u₃ : (1+ε/3)*((1+ε/3)*F.Φ t ((j:ℝ)-i)) ≤ (1+ε)*F.Φ t ((j:ℝ)-i) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hΦ
          have := mul_le_mul_of_nonneg_left hε₁.le hε.le
          linarith only [this,hε]
        change (1+ε/3)*(t*phi v (((j:ℝ)-i)/t))+_ ≤ _
        linarith only [u₂,u₃,b₂]
    calc _ ≤ (P.prod P).real ((E₁ ∪ E₂) ∪ E₃) := measureReal_mono incl (measure_ne_top _ _)
      _ ≤ (P.prod P).real E₁+(P.prod P).real E₂+(P.prod P).real E₃ :=
          (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
      _ ≤ (C₁+C₂+C₃)*Real.exp (-y) := by linarith only [q₁,q₂,q₃]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
          simp only [C]; linarith only [hA,hGB,hCA,hCA',hC₄]) (Real.exp_pos _).le
  · -- short durations
    let K := 3*(A*y^k)/ρ
    have hAk : A ≤ A*y^k := le_mul_of_one_le_right hA.le hyk
    have hKρ : K*ρ = 3*(A*y^k) := by simp only [K]; field_simp
    have hK : 1 ≤ K := by
      rw [show K = 3*(A*y^k)/ρ from rfl,one_le_div hρ₀]
      linarith only [hAk,hρA,hρ₀]
    have hWK : S.B L^2 ≤ K*S.B ρ^2 := by
      have h₁ : S.B L^2 ≤ S.B (A*y^k)^2 := pow_le_pow_left₀ hBL.le (h.B_mono hL₀ hsmall.le) 2
      have h₂ := h.physical.upperWidth hρt (show ρ ≤ A*y^k by linarith only [hAk,hρA,hρ₀])
      refine h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
      exact div_le_div_of_nonneg_right (by linarith only [hAk,hA]) hρ₀.le
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      ((hfree Ω P N B hm K ρ e z y hK g₆ hy₀.le).trans (mul_le_mul_of_nonneg_right (by
        simp only [C]; linarith only [hA,hGB,hCA,hCA',hC₁,hC₂,hC₃]) (Real.exp_pos _).le))
    intro w hw hn
    refine hw fun a b ha hb t₁ t₂ t₃ _ t₅ i j hij => ⟨?_,?_⟩
    · rintro p ⟨hp,hs,hf⟩
      have hdp : (p.displacement:ℝ) = (j:ℝ)-i := by
        simp only [History.displacement,hs,hf]; push_cast; ring
      have ht : 0 < time b-time a := sub_pos.mpr t₃
      have g := hn a b p ha hb t₁ (by rw [hKρ]; linarith only [t₂,t₅,hsmall]) hp (by
        rw [hs,hf,one_mul]; exact hij.imp (·.trans hWK) (·.trans hWK))
      rw [hdp] at g
      have u₁ := shape_slope hV (x := (j:ℝ)-i) ht.le
      have u₂ : F.slope*|(j:ℝ)-i| ≤ P₀*|(j:ℝ)-i|/S.B ρ := by
        rw [le_div_iff₀ hB]
        have := mul_le_mul_of_nonneg_right hsP (abs_nonneg ((j:ℝ)-i))
        linarith only [this]
      have u₃ : C₄*(K+y)*S.B ρ+2*|v 0| * (K*ρ) ≤ G*y^k := by
        have e₁ : K+y ≤ (3*A/ρ+1)*y^k := by
          have : K = 3*A/ρ*y^k := by simp only [K]; ring
          rw [this]; linarith only [hyk₃]
        have e₂ : C₄*(K+y)*S.B ρ ≤ C₄*((3*A/ρ+1)*y^k)*S.B ρ := by gcongr
        rw [hKρ]
        simp only [G]
        linarith only [e₂]
      have u₄ : G*y^k ≤ C*S.B L*y^k := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have e₁ : G = G/S.B 1*S.B 1 := by field_simp
        rw [e₁]
        exact mul_le_mul (by simp only [C]; linarith only [hA,hCA,hCA',hC₁,hC₂,hC₃,hC₄])
          hB₁L hB₁.le (by linarith only [hC])
      have u₅ := mul_nonneg hε.le (hV.nonneg (time b-time a) ((j:ℝ)-i) ht.le)
      linarith only [g,u₁,u₂,u₃,u₄,u₅]
    · intro _ hlong
      exfalso
      have e₁ : 2*A*y^k ≤ C*y^k := mul_le_mul_of_nonneg_right (by
        simp only [C]; linarith only [hGB,hCA,hCA',hC₁,hC₂,hC₃,hC₄]) (by positivity)
      linarith only [e₁,hlong,t₅,hsmall]

end TetrominoDeposition.Shells.Costs
