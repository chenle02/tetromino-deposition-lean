/-
Le Chen. P:tt-lines from the single changes and the slab costs. The number K of panels is
chosen first, then the constant C, then r₀, all before the place of the strip. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Lines.Strip
public import TetrominoDeposition.Shells.Lines.Counted
public import TetrominoDeposition.Shells.Lines.Chosen
public import TetrominoDeposition.Shells.Lines.Tuned

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter (Region)
open Insertion

universe v

/-- Coupled systems have the same clocks on the strip almost surely. -/
def SameClocks (μ : Measure AxisZ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (Θ : Measure (ι → Clock)) (lo hi W : ℝ), lo < hi →
    Coupled Θ μ (Region.mk lo hi (siteWindow 0 W)) →
      ∀ᵐ Z ∂Θ, ∀ i j, Agree (Region.mk lo hi (siteWindow 0 W)) (Z i).1 (Z j).1

variable {S : Scales} {v : ℝ → ℝ} {r s d D : ℝ} {K : ℕ}

theorem panel_width (hS : S.Physical v) (hd : 0 < d) (hd' : d ≤ 1) (hK : 0 < K) (hr₀ : 0 < r)
    (hr : S.t₀ ≤ d*r/K) : S.W r*(d/K) ≤ S.W (d*r/K) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have h := saving_large hS hd hd' hK hr
  have hB := (hS.pos r hr₀).le
  have h₁ := mul_self_le_mul_self (mul_nonneg (Real.sqrt_nonneg _) hB) h
  have h₂ : S.W r = S.B r*S.B r := by simp [Scales.W,Variables.width,sq]
  have h₃ : S.W (d*r/K) = S.B (d*r/K)*S.B (d*r/K) := by simp [Scales.W,Variables.width,sq]
  have h₄ : Real.sqrt (d*K)*S.B r*(Real.sqrt (d*K)*S.B r) = d*K*(S.B r*S.B r) := by
    have := Real.mul_self_sqrt (show 0 ≤ d*K by positivity)
    linear_combination (S.B r*S.B r)*this
  rw [h₄] at h₁
  rw [h₂,h₃,← mul_div_assoc,div_le_iff₀ hk]
  refine le_of_mul_le_mul_right ?_ hk
  linarith

theorem supply {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (hf : Measurable f)
    (hq : ∀ b, ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ ∀ z, ¬ Launch (f ω) b z)
    (cut : ∀ X, RegularAxis X → Cutting X) (hS : S.Physical v) (hcost : Costs.SlabCosts P f S v)
    (hsingle : SingleChanges.{v} P f S v) (hsame : SameClocks (P.map f)) :
    Prescribed (P.map f) S (v 0) := by
  intro d hd D δ H e η hD hδ hδ₁ hH he heδ hη hη₁
  have hd₀ : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hd₁ : d ≤ 1 := by rcases hd with rfl | rfl <;> norm_num
  have hD₀ : 0 ≤ D := by linarith
  obtain ⟨B₀,-,hslab⟩ := hcost
  obtain ⟨F,C₁,κ,hF,hC₁,hκ,hin⟩ := hslab (1/8) ⟨by norm_num,by norm_num⟩
  obtain ⟨A₀,w,hA₀,hw,hone⟩ := hsingle F (1/8) C₁ κ hC₁ hin
  have hC₀ : 0 < C₁ := by linarith
  let b := 32*(2*D/d+5)*C₁/η
  have hb : 0 ≤ b := by positivity
  let D₁ := max (w+1+1) (D+1)
  have hD₁ : w+1+1 ≤ D₁ := le_max_left _ _
  obtain ⟨g,β,κ₁,G,τ,β₂,κ₂,θ,δ₁,ρ₁,M,A,H₁,H₂,u₁,u₂,R₁,R₂,hg,hgain,hev⟩ :=
    chosen hS hF hd₀ hd₁ hD₀ hδ he (by linarith : 0 ≤ H) hC₁ hA₀.le (by linarith : 0 ≤ w+1) hD₁
      (le_max_right _ _) (load_one hb) (load_log hb) (v 0) κ
  obtain ⟨K,hK,hr⟩ := hev.exists
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hgain K
  have : NeZero K := ⟨hK.ne'⟩
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  let Hs : Bool → ℝ := fun l => if l then H₁ K else H₂ K
  have hHs : ∀ l, 1 ≤ Hs l := by intro l; cases l <;> simpa [Hs]
  obtain ⟨s₁,hs₁⟩ := eventually_atTop.mp ((hone Hs hHs).and
    (realized hS hF (D₁ := D₁) (by linarith) (load_one hb K) hC₁ hκ
      (⟨by norm_num,by norm_num⟩ : (1/8:ℝ) ∈ Ioo (0:ℝ) (1/4)) cut))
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
  refine ⟨C,max S.t₀ (max (max s₁ 1) S.t₀*K/d),(one_le_pow₀ hY).trans hC₂,le_max_left _ _,
    fun r hr₀ => ?_⟩
  have hrp : 0 < r := hS.t₀_pos.trans_le ((le_max_left _ _).trans hr₀)
  have hsr : max (max s₁ 1) S.t₀ ≤ d*r/K := by
    have := (le_max_right _ _).trans hr₀
    rw [div_le_iff₀ hd₀] at this
    rw [le_div_iff₀ hk]
    linarith
  have ht₀ : S.t₀ ≤ d*r/K := (le_max_right _ _).trans hsr
  have hs1 : 1 ≤ d*r/K := (le_max_right _ _).trans ((le_max_left _ _).trans hsr)
  obtain ⟨hone,hW,hreal⟩ := hs₁ (d*r/K) ((le_max_left _ _).trans ((le_max_left _ _).trans hsr))
  obtain ⟨s₀,hs₀,hs₀',hlev,hsz⟩ := hr r hrp ht₀ hW
  have hWt := panel_width hS hd₀ hd₁ hK hrp ht₀
  set s := d*r/K with hsd
  set t := d/K with htd
  refine ⟨s₀,hs₀,hs₀'.trans hC₄,fun a => ?_⟩
  intro Q
  have hs : 0 < s := by linarith
  have hKs : K*s = d*r := by rw [hsd]; field_simp
  have hWs : 0 < S.W s := by linarith
  have hWr : 0 < S.W r := hS.W_pos hrp
  have ht : 0 < t := hsz.post
  let m := centres S r s D
  have hm : (m:ℝ) ≤ D/t+2 := centres_le hWs hWr.le hD₀ ht hWt
  have hcard : Fintype.card (Boxes K m) ≤ n₀ := by
    have : m ≤ m₀ := by exact_mod_cast hm.trans (Nat.le_ceil _)
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hl₁,hl₂⟩ := loads (K := K) hC₀ hη hD₀ hd₀ hK hm
  have hg₁ : g ≤ 1 := by linarith [hsz.apart]
  have hroom : (w+1+3)*S.W s ≤ S.W r := by
    have h₁ : (w+1+3)*S.W s ≤ (D₁+1+1)*S.W s :=
      mul_le_mul_of_nonneg_right (by linarith) hWs.le
    exact h₁.trans (hsz.room'.trans (mul_le_of_le_one_left hWr.le hg₁))
  let Us : Bool → ℝ := fun l => if l then u₁ K else u₂ K
  obtain ⟨read,k,q,o,hread,hfin,hbox,hmass,hfail⟩ := hone (Boxes K m)
    (fun i => a+((i.1:ℕ):ℝ)*s) (place S s) (fun i => round (place S s i)) (fun i => i.2.2)
    a (a+d*r) (fun i => by
      have h₁ : 0 ≤ ((i.1:ℕ):ℝ)*s := by positivity
      have h₂ : (((i.1:ℕ):ℝ)+1)*s ≤ K*s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast i.1.isLt) hs.le
      constructor <;> linarith)
  obtain ⟨T,hT,hTl,hTp,hgood⟩ := hfail (η/16) Us (by positivity)
    (by intro l; cases l; exacts [hlev.one₂,hlev.one₁])
    (by
      intro l
      cases l
      · exact (add_le_add_left hl₂ _).trans g₄
      · exact (add_le_add_left hl₂ _).trans g₃)
  obtain ⟨O,hO,hOl,hOp,hold⟩ := old_event (P := P) (f := f) hin hs1 K m a (load_one hb K)
  have hOp' : P.real {ω | f ω ∉ O} ≤ η/8 :=
    hOp.trans (parameter hC₀ (by positivity) _ hl₁)
  have hfit : Fitted S a s (w+1) q o := by
    intro i x y h
    obtain ⟨h₁,h₂⟩ := (hbox i).2 x y h
    refine ⟨h₁,?_⟩
    have h₂ : |(y:ℝ)-round (place S s i)| ≤ w*S.W s := h₂
    have h₃ := abs_sub_round (place S s i)
    rw [abs_sub_comm] at h₃
    have h₄ := abs_sub_le (y:ℝ) (round (place S s i)) (place S s i)
    linarith
  have hQ : ∀ i x z, Insertion.Inside (q i).band (o i) x z → x ∈ Ioo Q.lo Q.hi ∧ z ∈ Q.sites := by
    intro i x z h
    have := hfit.strip (W := (D+1)*S.W r) hs (fun i => by
      have := place_le hWs hWr.le hD₀ i
      linarith) i x z h
    rwa [hKs] at this
  have hgrid {k₀ : ℕ} {l : Fin k₀ → Datum} (hA : Allowed D δ d l) :
      Grid S r s d t g D δ (w+1) K m l := by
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
  obtain ⟨L,hL,hmain⟩ := on_strip (Q := Q) (a := a) (s := s) (v := v 0) (w := S.W r) (g := g)
    (d := d) (t := t) (D := D) (δ := δ) (B := Y) (C := C) (η := η) (K := K) (O := O) (T := T)
    (pick := pick S r s d t K m) (y := face S r d t) (τ := aim S r s (R₁ K) K)
    (Post := fun k₀ l X z => (∀ j, Follows S (v 0) a r d e s₀ (l j) (act read k q o X z).1) ∧
      Single S (v 0) a r d e s₀ H l (points Q read k q o X z) (act read k q o X z).1)
    hf hq hread hfin (fun i => (hbox i).1) hQ hs.le rfl (by rw [hKs]) hY hmass' hO
    (by rw [hKs] at hOl; exact hOl) hOp' hT hTl hTp hη
    ((pow_le_pow_right₀ hY hcard).trans hC₂)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hcard) zero_le_two).trans hC₃)
    pick_meas (fun n => round_meas ((at_meas d (n*t)).const_mul _))
    (fun n => (((measurable_snd.snd.mul_const _).mul_const _).const_add _))
    (fun k₀ l hA => ⟨(hgrid hA).placed hfit,(hgrid hA).compatible hfit,fun i n hn z hz => by
      have h₁ : |(z:ℝ)-S.W r*(l i).at d (n*t)| ≤ g*S.W r := hz
      have h₂ := at_bound hd₀ (hA.1 i).1 (hA.1 i).2.1 ((hgrid hA).time hn)
      have h₃ : |S.W r*(l i).at d (n*t)| ≤ S.W r*D := by
        rw [abs_mul,abs_of_pos hWr]
        exact mul_le_mul_of_nonneg_left h₂ hWr.le
      have h₄ := abs_add_le ((z:ℝ)-S.W r*(l i).at d (n*t)) (S.W r*(l i).at d (n*t))
      rw [sub_add_cancel] at h₄
      have h₅ := mul_le_mul_of_nonneg_right hg₁ hWr.le
      change |(z:ℝ)-0| ≤ (D+1)*S.W r
      rw [sub_zero]
      linarith⟩)
    (fun k₀ l X x J hA hX hXT hJ happ => by
      refine hreal a d D δ e H (w+1) r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M (A K) (u₁ K) (u₂ K) (H₁ K)
        (H₂ K) (R₁ K) (R₂ K) w K m k₀ l Q read k q o X x J hsz hlev (by linarith) hA
        (hgrid hA).count hfit (act_change hfin.1 hread (fun i => (hbox i).1) hQ) hQ hJ happ ?_
        (hgood X x hXT)
      intro i m' j n hmj hn
      have h₁ := hold X.1 X.2 (fun n hn z => (still_iff hread X.2).mp
        (hX.2 ⟨n,Nat.lt_succ_of_le hn⟩) z) hX.1 m' j hmj (pick S r s d t K m (l i) n true).2.1
      have h₂ := (pick_place hn ((hgrid hA).count i n hn) true).2
      rw [← h₂]
      exact h₁)
  refine ⟨Seeds (Boxes K m) × Finset (Boxes K m),inferInstance,_,hL,points Q read k q o,
    act read k q o,act_change hfin.1 hread (fun i => (hbox i).1) hQ,fun ι _ hι Θ _ hΘ => ?_⟩
  obtain ⟨h₁,h₂,E,hE,hEp,hEl,hA⟩ := hmain ι hι Θ hΘ
    (hsame ι Θ a (a+d*r) _ (by linarith [mul_pos hd₀ hrp]) hΘ)
  exact ⟨h₁,h₂,E,hE,hEp,hEl,fun k₀ _ => hA k₀⟩

end TetrominoDeposition.Shells.Lines
