/-
Le Chen. L:tt-options, ordinary paths and the six options. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsPairs
public import TetrominoDeposition.Exchange.OptionsTight
public import TetrominoDeposition.Exchange.OptionsScales
public import TetrominoDeposition.Exchange.OptionsStays
public import TetrominoDeposition.Exchange.CommonSiteClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Shells.Variables (Scales)
open Graphical (Counts Time)

lemma System.NearCut.mono {s : System} {L e e' w w' : ℝ} (h : s.NearCut L e w) (he : e ≤ e')
    (hw : w ≤ w') : s.NearCut L e' w' := fun o ho J p c hr =>
  ⟨(h o ho J p c hr).1.trans (by linarith),fun h1 a ha h0 =>
    ((h o ho J p c hr).2 h1 a ha h0).trans hw⟩

lemma union_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω} {a b x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (h1 : P A ≤ ENNReal.ofReal (a*x))
    (h2 : P B ≤ ENNReal.ofReal (b*x)) : P (A ∪ B) ≤ ENNReal.ofReal ((a+b)*x) := by
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_union_le _ _).trans (add_le_add h1 h2)

/-- The clocks discarded for one size and one list. -/
def discard {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω) (N : Ω → Counts) (B : Ω → Cell.Bits)
    (good : Set Ω) (C s R β w : ℝ) (n : ℕ) (l : Ordered.Offers) : Set Ω :=
  {ω | ω ∉ good} ∪ {ω | ¬ GradientsAt (N ω) (B ω) (F.N n) (C+1) R} ∪
    {ω | C * F.N n + F.N n < (F.sample n l).reach ω + (F.sample n l).steps ω} ∪
    {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
      PathsAt (N ω) (B ω) (F.N n) l o s} ∪
    {ω | ¬ Tight (N ω) (B ω) (F.N n).toNNReal β w l} ∪
    {ω | ¬ Tight (N ω) (B ω) (F.N n).toNNReal β w (single l)}

theorem optionsSupply.{u} : OptionsSupply.{u} := by
  classical
  intro α hα Ω _ P _ N B hN Q v S hS hD
  obtain ⟨c₁,C₁,hc₁,hC₁,hW⟩ := hD
  refine ⟨min (1/4) (c₁/3),lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro b b₀ ρ ζ g η good hb hbb hρ hρ₀ hζ hζρ hη hηa hηb hg hgρ hgζ hG F R L sys hST hgrad hpath
  have hρ1 : ρ ≤ 1/4 := hρ₀.trans (min_le_left _ _)
  have hρ2 : ρ ≤ c₁/3 := hρ₀.trans (min_le_right _ _)
  have ha := hS.a_pos
  have ha2 : S.a < 1/2 := hS.ab.trans hS.b_lt
  have hg2 : g ≤ 1/2 := by nlinarith
  obtain ⟨c₂,C₂,hc₂,hC₂,hsize⟩ := hST
  obtain ⟨K₁,hK₁,hG1⟩ := hgrad (C₂+1) 1 (by linarith) one_pos
  obtain ⟨K₂,hK₂,hP1⟩ := hpath 1 one_pos
  set c : ℝ := min (min (c₁/4) (S.a/2)) 1 with hc
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hc1 : c ≤ c₁/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ S.a/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ 1 := min_le_right _ _
  let β := fun n : ℕ => S.B ((F.N n)^(1-1/4:ℝ))
  let w := fun n : ℕ => (F.N n)^(-c₁) * S.W (F.N n)
  let bad := fun (n : ℕ) (l : Ordered.Offers) =>
    discard F N B good C₂ (5*R n+5) (R n) (β n) (w n) n l
  let E := fun (n : ℕ) (l : Ordered.Offers) => toMeasurable P (bad n l)
  let Z := fun (n : ℕ) (l : Ordered.Offers) => lost F N B n l (5*R n+5)
  have hreg := (priceSampleSupply α (fun n => S.W n) ζ g Ω P N B good hN hG).1
  have hFN : ∀ n : ℕ, F.N n = (n:ℝ)^(1+ζ) := fun _ => rfl
  -- what holds off the event
  have off : ∀ n l, ∀ ω ∉ E n l, ω ∈ good ∧ GradientsAt (N ω) (B ω) (F.N n) (C₂+1) (R n) ∧
      (F.sample n l).reach ω + (F.sample n l).steps ω ≤ C₂ * F.N n + F.N n ∧
      (∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
        PathsAt (N ω) (B ω) (F.N n) l o (5*R n+5)) ∧
      Tight (N ω) (B ω) (F.N n).toNNReal (β n) (w n) l ∧
      Tight (N ω) (B ω) (F.N n).toNNReal (β n) (w n) (single l) := by
    intro n l ω hω
    have h := fun k => hω (subset_toMeasurable P (bad n l) k)
    change ¬ (((((_ ∨ _) ∨ _) ∨ _) ∨ _) ∨ _) at h
    simp only [not_or] at h
    obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
    exact ⟨not_not.mp h1,not_not.mp h2,not_lt.mp h3,not_not.mp h4,not_not.mp h5,not_not.mp h6⟩
  have hlog : ∀ (q : ℝ) (n : ℕ), 0 ≤ Real.log (2+n)^q := fun q n =>
    Real.rpow_nonneg (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])) _
  have hbulk : ∀ (n : ℕ) (o : Cut), 1 ≤ n → o ∈ bulk n (F.N n) ρ → 0 < o.1 ∧ o.1 < F.N n := by
    intro n o hn ho
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h1 : 0 < o.1 := (Real.rpow_pos_of_pos hn0 _).trans_le ho.1
    exact ⟨h1,by linarith [ho.2.1]⟩
  have hbig := cost_big hS b₀ 10 (show (0:ℝ) < 3/4 by norm_num)
  -- the first conclusion
  have core : ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, ∀ ω ∉ E n l,
      ∀ o ∈ bulk n (F.N n) ρ, (o,ω) ∉ Z n l → 0 < (F.sample n l).weight o ω →
        PathsAt (N ω) (B ω) (F.N n) l o (L n) ∧ ∀ X, (sys n l o ω X).Admissible →
          (sys n l o ω X).NearCut (L n) (1+2*R n)
            ((n:ℝ)^(-c) * S.W ((n:ℝ)^(1-ρ/2))) := by
    have hlogs : ∀ᶠ n : ℕ in atTop, 5*R n+5 ≤ L n := by
      have ht : Tendsto (fun n : ℕ => Real.log (2+n)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
      filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hbb)).comp ht).eventually_ge_atTop 10,
        ht.eventually_ge_atTop 1] with n h1 h2
      have h3 : L n = Real.log (2+n)^(b₀-b) * R n := by
        change _ = _ * Real.log (2+n)^b
        rw [← Real.rpow_add (by linarith),sub_add_cancel]
      have h4 : 1 ≤ R n := Real.one_le_rpow h2 hb.le
      have h1' : 10 ≤ Real.log (2+n)^(b₀-b) := h1
      rw [h3]
      nlinarith
    filter_upwards [hbig,cost_big hS b 10 (show (0:ℝ) < 3/4 by norm_num),
      near_room hS hρ hρ1 hρ2 hζ hζρ hc1 hc2,hlogs,eventually_ge_atTop 1]
      with n h1 h2 h3 h4 hn l ω hω o ho hz hw
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    obtain ⟨h5,h6,h7,-,h8,h9⟩ := off n l ω hω
    obtain ⟨o1,o2⟩ := hbulk n o hn ho
    have hP := paths_off hG hz o1.le o2.le hw
    refine ⟨hP.mono h4,fun X hX => ?_⟩
    have hβ : (n:ℝ)^(3/4:ℝ) ≤ (F.N n)^(1-1/4:ℝ) := by
      rw [hFN,← Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h10 : 10*L n+10 ≤ β n := h1 _ hβ
    have h11 : 10*R n+10 ≤ β n := h2 _ hβ
    have hR0 : 0 ≤ R n := hlog b n
    have hL0 : 0 ≤ L n := hlog b₀ n
    have hN0 : 0 ≤ F.N n := by linarith
    have hr : reachVal (N ω) (B ω) (F.N n).toNNReal ((F.N n).toNNReal:ℝ) l ≤
        (C₂+1)*F.N n+5 := by
      have e : (F.sample n l).reach ω =
          reachVal (N ω) (B ω) (F.N n).toNNReal (F.N n) l := by
        change ite _ _ _ = _
        rw [ite_eq_left h5]; rfl
      rw [Real.coe_toNNReal _ hN0,← e]
      have := ((hreg n l).sizes ω).2
      linarith
    exact (System.near_cut (s := sys n l o ω X) hX h6 hr hP (by linarith) h8 h9
      (by linarith)).mono (by linarith) h3
  refine ⟨c,K₁+C₂/c₂+K₂+C₁+C₁,E,Z,hc0,by positivity,?_,?_⟩
  · have htop : Tendsto (fun n : ℕ => F.N n) atTop atTop :=
      nat_power (show 0 < 1+ζ by linarith)
    filter_upwards [core,hG1,hsize,hP1,htop.eventually hW,sites_room hS hg2,
      eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6 hn l hl
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    have hNn : (n:ℝ) ≤ F.N n := by
      rw [hFN]
      conv_lhs => rw [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hN0 : 0 < F.N n := hn0.trans_le hNn
    have hx : (0:ℝ) ≤ (n:ℝ)^(-c) := by positivity
    have hinv : (n:ℝ)^(-1:ℝ) ≤ (n:ℝ)^(-c) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    refine ⟨measurableSet_toMeasurable _ _,?_,lost_meas hN hG n l _,
      lost_null hN hG (measurableSet_toMeasurable _ _)
        (fun ω hω => (off n l ω hω).2.2.2.1) _,h1 l⟩
    change P (toMeasurable P (bad n l)) ≤ _
    rw [measure_toMeasurable]
    obtain ⟨hw1,hw2⟩ := allowed_window hl h6
    have hsq : (n:ℝ)^(2:ℝ) ≤ (F.N n)^(2:ℝ) := Real.rpow_le_rpow hn0.le hNn two_pos.le
    have hh : ((F.N n).toNNReal:ℝ) = F.N n := Real.coe_toNNReal _ hN0.le
    have hdec : C₁*(F.N n)^(-c₁) ≤ C₁*(n:ℝ)^(-c) := by
      refine mul_le_mul_of_nonneg_left ?_ hC₁.le
      rw [hFN,← Real.rpow_mul hn0.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
    have p0 : P {ω | ω ∉ good} ≤ ENNReal.ofReal (0*(n:ℝ)^(-c)) := by
      rw [ae_iff.mp hG.2.1]; exact bot_le
    have p1 : P {ω | ¬ GradientsAt (N ω) (B ω) (F.N n) (C₂+1) (R n)} ≤
        ENNReal.ofReal (K₁*(n:ℝ)^(-c)) :=
      h2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hinv hK₁.le))
    have p2 : P {ω | C₂*F.N n+F.N n < (F.sample n l).reach ω+(F.sample n l).steps ω} ≤
        ENNReal.ofReal (C₂/c₂*(n:ℝ)^(-c)) := by
      refine (h3 l hl _ hN0.le).trans (ENNReal.ofReal_le_ofReal ?_)
      have q1 : Real.exp (-c₂*F.N n) ≤ (c₂*n)⁻¹ := by
        rw [neg_mul,Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        have := Real.add_one_le_exp (c₂*F.N n)
        have : c₂*n ≤ c₂*F.N n := by gcongr
        linarith
      calc C₂*Real.exp (-c₂*F.N n) ≤ C₂*(c₂*n)⁻¹ := by gcongr
        _ = C₂/c₂*(n:ℝ)^(-1:ℝ) := by rw [Real.rpow_neg_one,mul_inv]; ring
        _ ≤ _ := by gcongr
    have p3 : P {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
        PathsAt (N ω) (B ω) (F.N n) l o (5*R n+5)} ≤ ENNReal.ofReal (K₂*(n:ℝ)^(-c)) :=
      (h4 l hl).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hinv hK₂.le))
    have p4 : P {ω | ¬ Tight (N ω) (B ω) (F.N n).toNNReal (β n) (w n) l} ≤
        ENNReal.ofReal (C₁*(n:ℝ)^(-c)) := by
      have q := (h5 0 l.size (.free l.site) fun i => by
        have := hw1 i
        change |(l.site i:ℝ)-0| ≤ _ at this
        rw [sub_zero] at this
        exact this.trans hsq).2
      refine (tight_prob hN (by rw [hh]; exact q)).trans (ENNReal.ofReal_le_ofReal hdec)
    have p5 : P {ω | ¬ Tight (N ω) (B ω) (F.N n).toNNReal (β n) (w n) (single l)} ≤
        ENNReal.ofReal (C₁*(n:ℝ)^(-c)) := by
      have q := (h5 0 (single l).size (.free (single l).site) fun i => by
        change |(l.j:ℝ)| ≤ _
        change |(l.j:ℝ)-0| ≤ _ at hw2
        rw [sub_zero] at hw2
        exact hw2.trans hsq).2
      refine (tight_prob hN (by rw [hh]; exact q)).trans (ENNReal.ofReal_le_ofReal hdec)
    have q1 := union_power le_rfl hK₁.le hx p0 p1
    have q2 := union_power (by positivity) (by positivity) hx q1 p2
    have q3 := union_power (by positivity) hK₂.le hx q2 p3
    have q4 := union_power (by positivity) hC₁.le hx q3 p4
    have q5 := union_power (by positivity) hC₁.le hx q4 p5
    rw [zero_add] at q5
    exact q5
  · intro T K Λ δ w₀ hT hK hδ hw₀
    filter_upwards [core,hbig,sites_room hS hg2,eventually_ge_atTop 2,
      (nat_power hc0).eventually_ge_atTop (max (1/K) (2/w₀))]
      with n h1 h2 h3 hn h4 l hl ω hω o ho hz hw X hX j hj r hLP h h0 hhδ hh8
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by linarith
    have hn0 : (0:ℝ) < n := by linarith
    obtain ⟨r1,r2⟩ := radius_range (by linarith) hn1 hj
    have hr0 : 0 < (n:ℝ)^(1-ρ/2) := by positivity
    have hr : 0 < r := hr0.trans_le r1
    have hWW : S.W ((n:ℝ)^(1-ρ/2)) ≤ S.W r := width_mono hS hr0 r1
    have hW0 : 0 ≤ S.W ((n:ℝ)^(1-ρ/2)) := sq_nonneg _
    have hdec : (n:ℝ)^(-c) ≤ K ∧ (n:ℝ)^(-c) ≤ w₀/2 := by
      rw [Real.rpow_neg hn0.le]
      constructor
      · have := inv_anti₀ (by positivity) ((le_max_left _ _).trans h4)
        simpa using this
      · have := inv_anti₀ (by positivity) ((le_max_right _ _).trans h4)
        simpa using this
    obtain ⟨hw1,hw2⟩ := allowed_window hl h3
    have hgood := (off n l ω hω).1
    have hcut : |(o.2:ℝ)| ≤ (n:ℝ)^(4:ℝ) := ho.2.2
    have hsum : (n:ℝ)^(2:ℝ)+(n:ℝ)^(4:ℝ) ≤ (n:ℝ)^(6:ℝ) := by
      have e2 : (n:ℝ)^(2:ℝ) = (n:ℝ)^2 := by exact_mod_cast Real.rpow_natCast (n:ℝ) 2
      have e4 : (n:ℝ)^(4:ℝ) = (n:ℝ)^4 := by exact_mod_cast Real.rpow_natCast (n:ℝ) 4
      have e6 : (n:ℝ)^(6:ℝ) = (n:ℝ)^6 := by exact_mod_cast Real.rpow_natCast (n:ℝ) 6
      rw [e2,e4,e6]
      have a1 : (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ hn1 (by norm_num)
      have a2 : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
      have a3 : (n:ℝ)^6 = (n:ℝ)^2*(n:ℝ)^4 := by ring
      have a4 : (0:ℝ) ≤ (n:ℝ)^4 := by positivity
      rw [a3]
      nlinarith
    have hrn : (n:ℝ)^(3/4:ℝ) ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans r1
    have h10 : 10*L n+10 ≤ S.B r := h2 r hrn
    have hL0 : 0 ≤ L n := hlog b₀ n
    refine System.stays_at (s := sys n l o ω X) (M := (n:ℝ)^(6:ℝ)) hX
      ((h1 l ω hω o ho hz hw).2 X hX) hr hT (by linarith)
      ((mul_le_mul_of_nonneg_right hdec.1 hW0).trans (mul_le_mul_of_nonneg_left hWW hK.le))
      ((mul_le_mul_of_nonneg_right hdec.2 hW0).trans
        (mul_le_mul_of_nonneg_left hWW (by positivity)))
      (fun J => PriceTable.mABot_ne_bot_of_good (hG.2.2.1 ω hgood) _)
      (r2.trans (Real.rpow_le_rpow_of_exponent_le hn1 (show 1-ρ/4 ≤ 1+ζ by linarith)))
      (Real.rpow_le_rpow_of_exponent_le hn1 (show 1+ζ ≤ 6 by linarith)) ?_ hLP hhδ (hh8.trans hT)
    intro J k
    change |_ - (o.2:ℝ)| ≤ _
    have hs : |(((sys n l o ω X).offers J).site k:ℝ)| ≤ (n:ℝ)^(2:ℝ) := by
      cases J with
      | true =>
        have := hw1 k
        change |(l.site k:ℝ)-0| ≤ _ at this
        rwa [sub_zero] at this
      | false =>
        change |(l.j:ℝ)-0| ≤ _ at hw2
        rw [sub_zero] at hw2
        exact hw2
    exact (abs_sub _ _).trans (by linarith)

end TetrominoDeposition.Exchange
