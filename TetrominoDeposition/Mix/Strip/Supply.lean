/-
Le Chen. L:mix-a71: the lines for all fractions at once, from the inputs
of one fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Single
public import TetrominoDeposition.Mix.Strip.Chosen
public import TetrominoDeposition.Shells.Lines.Same

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ Tag)
open Shells Shells.Lines
open Diameter (splice_before_lt_after)

variable {κ : Const}

open Diameter (Region)
open Insertion

universe u

/-- A statement that holds along `big` holds from one sticky age on, for all units. -/
lemma ev_first {κ : Const} {P : Units κ → ℝ → Prop} (h : Ev κ P) :
    ∃ t₁, ∀ (U : Units κ) (s : ℝ), t₁ ≤ U.α*s → P U s := big_iff.1 h

/-- L:mix-a71 for all fractions with common constants. The bound C and the first sticky age r₁
come before the units, the clocks and the radius. -/
theorem supply (κ : Const) {C₁ p R₀ t₁ : ℝ} {ν : ℕ} (hC₁ : 1 ≤ C₁) (hν : 1 ≤ ν) (hp : 0 < p)
    (hR₀ : 0 < R₀) (cut : ∀ X, RegularAxis X → Cutting X) {d D δ H e η : ℝ} (hd : d = 1 ∨ d = 1/2)
        (hD : 2 ≤ D) (hδ : 0 < δ)
    (hδ₁ : δ < 1) (hH : D+1 < H) (he : 0 < e) (heδ : e < δ/20) (hη : 0 < η) :
    ∃ C r₁ : ℝ, 1 ≤ C ∧ 1 ≤ r₁ ∧ ∀ (U : Units κ) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → AxisZ),
      System U P f C₁ ν p R₀ t₁ →
      ∀ r : ℝ, r₁ ≤ U.α*r →
        LinesAt (P.map f) U.v r (U.S.W r) (U.b r) d D δ H e η C := by
  have hd₀ : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hd₁ : d ≤ 1 := by rcases hd with rfl | rfl <;> norm_num
  have hD₀ : 0 ≤ D := by linarith
  let A₀ := rate p
  have hA₀ : 0 < A₀ := rate_pos p
  let w := R₀
  have hw : 0 < w := hR₀
  have hC₀ : 0 < C₁ := by linarith
  let b := 32*(2*D/d+5)*C₁/η
  have hb : 0 ≤ b := by positivity
  let D₁ := max (w+1+1) (D+1)
  have hD₁ : w+1+1 ≤ D₁ := le_max_left _ _
  obtain ⟨g,β,κ₁,G,τ,β₂,κ₂,θ,δ₁,ρ₁,M,A,H₁,H₂,u₁,u₂,R₁,R₂,hg,hgain,hev⟩ :=
    chosen κ hd₀ hd₁ hD₀ hδ he (by linarith : 0 ≤ H) hC₁ hA₀.le (by linarith : 0 ≤ w+1) hD₁
      (le_max_right _ _) (load_one hb) (load_log hb) ν
  obtain ⟨K,hK,hr⟩ := hev.exists
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hgain K
  have : NeZero K := ⟨hK.ne'⟩
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  let Hs : Bool → ℝ := fun l => if l then H₁ K else H₂ K
  have hHs : ∀ l, 1 ≤ Hs l := by intro l; cases l <;> simpa [Hs]
  let c₀ : Bool → ℝ := fun l => max t₁ κ.t₀*(4*(⌈4*Hs l^2⌉₊:ℝ))
  obtain ⟨s₂,hs₂⟩ := ev_first (κ := κ)
    (realized (κ := κ) (D₁ := D₁) (by linarith) (load_one hb K) hC₁ hν
      (⟨by norm_num,by norm_num⟩ : (1/8:ℝ) ∈ Ioo (0:ℝ) (1/4)) cut)
  let s₁ := max s₂ (max (c₀ true) (c₀ false))
  -- the constants before r
  let m₀ := ⌈D/(d/K)+2⌉₊
  let n₀ := K*((2*m₀+1)*2)
  let Y := Real.exp (A₀*(H₁ K^2+H₂ K^2))
  have hY : 1 ≤ Y := Real.one_le_exp (by positivity)
  let C := Y^n₀+2*2^n₀+|4*R₁ K*K|
  have hC₂ : Y^n₀ ≤ C := by
    have : (0:ℝ) ≤ 2*2^n₀ := by positivity
    have := abs_nonneg (4*R₁ K*K)
    simp only [C]; linarith
  have hC₃ : 2*2^n₀ ≤ C := by
    have : 0 ≤ Y^n₀ := by positivity
    have := abs_nonneg (4*R₁ K*K)
    simp only [C]; linarith
  have hC₄ : 4*R₁ K*K ≤ C := by
    have h₁ : 0 ≤ Y^n₀ := by positivity
    have h₂ : (0:ℝ) ≤ 2*2^n₀ := by positivity
    have := le_abs_self (4*R₁ K*K)
    simp only [C]; linarith
  refine ⟨C,max 1 (max s₁ κ.t₀*K/d),(one_le_pow₀ hY).trans hC₂,le_max_left _ _,
    fun U Ω _ P _ f hS r hr₀ => ?_⟩
  have hf := hS.meas
  have hq := hS.quiet
  have hrp : 0 < r :=
    pos_of_mul_pos_right (zero_lt_one.trans_le ((le_max_left _ _).trans hr₀)) U.α_pos.le
  have hsr : max s₁ κ.t₀ ≤ U.α*(d*r/K) := by
    have := (le_max_right _ _).trans hr₀
    rw [div_le_iff₀ hd₀] at this
    rw [show U.α*(d*r/K) = U.α*r*d/K by ring,le_div_iff₀ hk]
    exact this
  have ht₀ : κ.t₀ ≤ U.α*(d*r/K) := (le_max_right _ _).trans hsr
  have hs₃ : s₁ ≤ U.α*(d*r/K) := (le_max_left _ _).trans hsr
  have hreal := (hs₂ U (d*r/K) ((le_max_left _ _).trans hs₃)).2
  have hW := U.one_le_W (d*r/K)
  have hcs : ∀ l, c₀ l ≤ U.α*(d*r/K) := by
    intro l
    refine le_trans ?_ ((le_max_right _ _).trans hs₃)
    cases l
    exacts [le_max_right _ _,le_max_left _ _]
  have hone := single_at hS cut hC₁ hp hR₀ hHs ht₀ hcs
  have hsame : SameClocks (P.map f) := by
    obtain ⟨read,-,he,-⟩ := hS.rules
    exact same_clocks hf hq he
  have hsr₀ : d*r/K ≤ r := by
    rw [div_le_iff₀ hk]
    have : (1:ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  obtain ⟨s₀,hs₀,hs₀',hlev,hsz⟩ := hr U r hrp ht₀ hW
  have hWt := width_ratio U ht₀ hsr₀ (show d*r/K = r*(d/K) by ring)
  set s := d*r/K with hsd
  set t := d/K with htd
  refine ⟨s₀,hs₀,hs₀'.trans hC₄,fun a => ?_⟩
  intro Q
  have hs : 0 < s := U.pos_of_ge ht₀
  have hKs : K*s = d*r := by rw [hsd]; field_simp
  have hWs : 0 < U.S.W s := by linarith
  have hWr : 0 < U.S.W r := U.W_pos _
  have ht : 0 < t := hsz.post
  let m := centres U.S r s D
  have hm : (m:ℝ) ≤ D/t+2 := centres_le hWs hWr.le hD₀ ht hWt
  have hcard : Fintype.card (Boxes K m) ≤ n₀ := by
    have : m ≤ m₀ := by exact_mod_cast hm.trans (Nat.le_ceil _)
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hl₁,hl₂⟩ := loads (K := K) hC₀ hη hD₀ hd₀ hK hm
  have hg₁ : g ≤ 1 := by linarith [hsz.apart]
  have hroom : (w+1+3)*U.S.W s ≤ U.S.W r := by
    have h₁ : (w+1+3)*U.S.W s ≤ (D₁+1+1)*U.S.W s :=
      mul_le_mul_of_nonneg_right (by linarith) hWs.le
    exact h₁.trans (hsz.room'.trans (mul_le_of_le_one_left hWr.le hg₁))
  let Vs : Bool → ℝ := fun l => if l then u₁ K else u₂ K
  obtain ⟨read,k,q,o,hread,hfin,hbox,hmass,hfail⟩ := hone (Boxes K m)
    (fun i => a+((i.1:ℕ):ℝ)*s) (place U.S s) (fun i => round (place U.S s i)) (fun i => i.2.2)
    a (a+d*r) (fun i => by
      have h₁ : 0 ≤ ((i.1:ℕ):ℝ)*s := by positivity
      have h₂ : (((i.1:ℕ):ℝ)+1)*s ≤ K*s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast i.1.isLt) hs.le
      constructor <;> linarith)
  obtain ⟨T,hT,hTl,hTp,hgood⟩ := hfail (η/16) Vs (by positivity)
    (by intro l; cases l; exacts [hlev.one₂,hlev.one₁])
    (by
      intro l
      cases l
      · exact (add_le_add_left hl₂ _).trans g₄
      · exact (add_le_add_left hl₂ _).trans g₃)
  obtain ⟨O,hO,hOl,hOp,hold⟩ := old_event hS.costs ht₀ K m a (load_one hb K)
  have hOp' : P.real {ω | f ω ∉ O} ≤ η/8 :=
    hOp.trans (parameter hC₀ (by positivity) _ hl₁)
  have hfit : Fitted U.S a s (w+1) q o := by
    intro i x y h
    obtain ⟨h₁,h₂⟩ := (hbox i).2 x y h
    refine ⟨h₁,?_⟩
    have h₂ : |(y:ℝ)-round (place U.S s i)| ≤ w*U.S.W s := h₂
    have h₃ := abs_sub_round (place U.S s i)
    rw [abs_sub_comm] at h₃
    have h₄ := abs_sub_le (y:ℝ) (round (place U.S s i)) (place U.S s i)
    linarith
  have hQ : ∀ i x z, Insertion.Inside (q i).band (o i) x z → x ∈ Ioo Q.lo Q.hi ∧ z ∈ Q.sites := by
    intro i x z h
    have := hfit.strip (W := (D+1)*U.S.W r) hs (fun i => by
      have := place_le hWs hWr.le hD₀ i
      linarith) i x z h
    rwa [hKs] at this
  have hgrid {k₀ : ℕ} {l : Fin k₀ → Datum} (hA : Allowed D δ d l) :
      Grid U.S r s d t g D δ (w+1) K m l := by
    refine ⟨hs,hW,hWr,hd₀,ht,hsz.full,hsz.apart,
      (mul_le_mul_of_nonneg_right (by linarith) hWs.le).trans hsz.room',hA,fun i n hn => ?_⟩
    refine slot_centres hWs hWr.le (at_bound hd₀ (hA.1 i).1 (hA.1 i).2.1 ⟨by positivity,?_⟩)
    rw [← hsz.full]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) ht.le
  have hmass' (i : Boxes K m) : (mass (P.map f) read (q i))⁻¹ ≤ ENNReal.ofReal Y := by
    refine (hmass i).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hA₀.le)))
    rcases i.2.2
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨L,hL,hmain⟩ := on_strip (Q := Q) (a := a) (s := s) (v := U.v) (w := U.S.W r) (g := g)
    (d := d) (t := t) (D := D) (δ := δ) (B := Y) (C := C) (η := η) (K := K) (O := O) (T := T)
    (pick := pick U.S r s d t K m) (y := face U.S r d t) (τ := aim U r s (R₁ K) K)
    (Post := fun k₀ l X z => (∀ j, FollowsLine (U.S.W r) (U.b r) U.v a r d e s₀ (l j) (act read k q
        o X z).1) ∧
      SingleLine (U.S.W r) (U.b r) U.v a r d e s₀ H l (points Q read k q o X z) (act read k q o X
          z).1)
    hf hq hread hfin (fun i => (hbox i).1) hQ hs.le rfl (by rw [hKs]) hY hmass' hO
    (by rw [hKs] at hOl; exact hOl) hOp' hT hTl hTp hη
    ((pow_le_pow_right₀ hY hcard).trans hC₂)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hcard) zero_le_two).trans hC₃)
    pick_meas (fun n => round_meas ((at_meas d (n*t)).const_mul _))
    (fun n => (((measurable_snd.snd.mul_const _).mul_const _).const_add _))
    (fun k₀ l hA => ⟨(hgrid hA).placed hfit,(hgrid hA).compatible hfit,fun i n hn z hz => by
      have h₁ : |(z:ℝ)-U.S.W r*(l i).at d (n*t)| ≤ g*U.S.W r := hz
      have h₂ := at_bound hd₀ (hA.1 i).1 (hA.1 i).2.1 ((hgrid hA).time hn)
      have h₃ : |U.S.W r*(l i).at d (n*t)| ≤ U.S.W r*D := by
        rw [abs_mul,abs_of_pos hWr]
        exact mul_le_mul_of_nonneg_left h₂ hWr.le
      have h₄ := abs_add_le ((z:ℝ)-U.S.W r*(l i).at d (n*t)) (U.S.W r*(l i).at d (n*t))
      rw [sub_add_cancel] at h₄
      have h₅ := mul_le_mul_of_nonneg_right hg₁ hWr.le
      change |(z:ℝ)-0| ≤ (D+1)*U.S.W r
      rw [sub_zero]
      linarith⟩)
    (fun k₀ l X x J hA hX hXT hJ happ => by
      refine hreal a d D δ e H (w+1) r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M (A K) (u₁ K) (u₂ K) (H₁ K)
        (H₂ K) (R₁ K) (R₂ K) w K m k₀ l Q read k q o X x J hsz hlev (by linarith) hA
        (hgrid hA).count hfit (act_change hfin.1 hread (fun i => (hbox i).1) hQ) hQ hJ happ ?_
        (hgood X x hXT)
      intro i m' j n hmj hn
      have h₁ := hold X.1 X.2 (fun n hn z => (still_iff hread X.2).mp
        (hX.2 ⟨n,Nat.lt_succ_of_le hn⟩) z) hX.1 m' j hmj (pick U.S r s d t K m (l i) n true).2.1
      have h₂ := (pick_place hn ((hgrid hA).count i n hn) true).2
      rw [← h₂]
      exact h₁)
  refine ⟨Seeds (Boxes K m) × Finset (Boxes K m),inferInstance,_,hL,points Q read k q o,
    act read k q o,act_change hfin.1 hread (fun i => (hbox i).1) hQ,fun ι _ hι Θ _ hΘ => ?_⟩
  obtain ⟨h₁,h₂,E,hE,hEp,hEl,hA⟩ := hmain ι hι Θ hΘ
    (hsame ι Θ a (a+d*r) _ (by linarith [mul_pos hd₀ hrp]) hΘ)
  exact ⟨h₁,h₂,E,hE,hEp,hEl,fun k₀ _ => hA k₀⟩

end TetrominoDeposition.Mix.Strip
