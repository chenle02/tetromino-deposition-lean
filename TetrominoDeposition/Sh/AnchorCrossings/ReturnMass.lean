/- Le Chen. D1. Middle-quarter returns. Adapted from Lines.Returns for anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.PartsTarget
public import TetrominoDeposition.Sh.AnchorCrossings.Insert
public import TetrominoDeposition.Sh.AnchorCrossings.Pay
public import TetrominoDeposition.Shells.Lines.Returns

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
open Refill (cost)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

open Diameter (panel)
open Common (panel_product)
variable {S : Scales} {X : AxisZ} {u s v d : ℝ} {k : ℕ} {i : ℤ}

def Return (v u h w g : ℝ) (i : ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, panel u h X p ∧ p.start = i ∧ p.finish = i ∧
    p.Confined none (siteWindow i w) ∧ cost v p ≤ -g

/-- Insertion is harmless even at a joint between two pieces. -/
lemma return_increasing {X Y : AxisZ} {t : ℝ} {z : Tag} {g : ℝ}
    (he : ∀ r y, Launch Y r y ↔ Launch X r y ∨ (r = t ∧ y = z))
    (hn : ∀ y, ¬ Launch X t y) (hx : RegularAxis X) (hy : RegularAxis Y)
    (hr : Return v u s d g i X) : Return v u s d g i Y := by
  obtain ⟨p,hp,hs,hf,hw,hc⟩ := hr
  have ha : Adds {(t,z)} ⟨X,hx⟩ ⟨Y,hy⟩ := by
    refine ⟨?_,fun r y => ?_⟩
    · rintro _ rfl
      exact hn
    · simpa only [mem_singleton_iff,Prod.mk.injEq] using he r y
  obtain ⟨q,hq,h₁,h₂,h₃,h₄⟩ := retain (finite_singleton _) ha hp v
  refine ⟨q,hq,h₁.trans hs,h₂.trans hf,?_,h₃.trans hc⟩
  intro c ht
  have ht' := ht.2
  rw [hq.2.1,hq.2.2] at ht'
  rw [h₄ c ht.1 ht']
  exact hw c ⟨ht.1,by rw [hp.2.1,hp.2.2]; exact ht'⟩

lemma return_join (h : Cutting X) (hk : 1 ≤ k)
    (hg : ∀ j < k, Return v (u+(j:ℕ)*s) s (d*S.W s) (S.B s) i X) :
    Return v u (k*s) (d*S.W s) (k*S.B s) i X := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hg 0 (by decide)
  | succ k _ ih =>
    obtain ⟨p,hp,hs,hf,hp',hv⟩ := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    obtain ⟨q,hq,hs',hf',hq',hv'⟩ := hg k (Nat.lt_succ_self _)
    have he := hf.trans hs'.symm
    obtain ⟨hr,hr'⟩ := Diameter.splice_two h hp hq he
    refine ⟨p.join q,?_,hs,hr'.trans hf',Interior.cyl_join h hp hq he hp' hq',?_⟩
    · unfold panel
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hr
    · have hj : cost v (p.join q) = cost v p + cost v q := by
        rw [cost,cost,cost,splice_join_pay]
        simp only [History.duration,History.join,hp.2.2,hq.2.1]
        ring
      rw [hj,Nat.cast_succ]
      linarith only [hv,hv']

def Returns (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∃ D p t₁ : ℝ, 1 ≤ D ∧ 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a : ℝ, ∀ z : ℤ,
      let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
      ∃ E : Set AxisZ, Reads (Return v a t (D*S.W t) (S.B t) z) E ∧
        R.Local (fun X => X ∈ E) ∧ R.Increasing E ∧ p ≤ μ.real E

def Levels (μ : Measure AxisZ) (S : Scales) (v A R : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∀ᶠ s : ℝ in atTop, ∀ (u : ℝ) (i : ℤ),
    let Q := Region.mk u (u+s/4) (siteWindow i (R*S.W s))
    ∃ F : Set AxisZ, MeasurableSet F ∧ Q.Local (fun X => X ∈ F) ∧ Q.Increasing F ∧
      Real.exp (-A*H^2) ≤ μ.real F ∧
      ∀ X, RegularAxis X → X ∈ F → Return v u (s/4) (R*S.W s) (H*S.B s) i X

theorem levels {μ : Measure AxisZ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hl : Diameter.ClockLaw μ) (hS : S.Physical f) (hG : Returns μ S v) :
    ∃ A R : ℝ, 0 < A ∧ 1 ≤ R ∧ Levels μ S v A R := by
  obtain ⟨R,p,t₁,hR,hp,ht,hg⟩ := hG
  have hR₀ := zero_lt_one.trans_le hR
  let A := |Real.log p|+1
  have hA : 0 < A := by unfold A; positivity
  have ha : Real.exp (-A) ≤ p := by
    rw [← Real.le_log_iff_exp_le hp]
    unfold A
    linarith only [neg_le_abs (Real.log p)]
  refine ⟨5*A,R,by positivity,hR,fun H hH => ?_⟩
  let k := ⌈4*H^2⌉₊
  have hk' : 4*H^2 ≤ k := Nat.le_ceil _
  have hk : 1 ≤ k := by
    have : (1:ℝ) ≤ k := by nlinarith only [hk',hH]
    exact_mod_cast this
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hk₂ : (k:ℝ) ≤ 5*H^2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*H^2)).le
    nlinarith only [this,hH]
  filter_upwards [eventually_ge_atTop (t₁*(4*k))] with s hs u i
  let t := s/(4*k)
  have hs' : t₁ ≤ t := (le_div_iff₀ (by positivity)).2 hs
  have ht₀ : 0 < t := zero_lt_one.trans_le (hS.t₀_ge.trans (ht.trans hs'))
  have hkt : (k:ℝ)*t = s/4 := by unfold t; field_simp
  have hts : t ≤ s := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hkt,hk₁,ht₀]
  have hBt := hS.pos _ ht₀
  have hW : S.W t ≤ S.W s :=
    pow_le_pow_left₀ hBt.le (hS.mono ht₀ (ht₀.trans_le hts) hts) 2
  choose F hF using fun j : Fin k => hg t hs' (u+(j:ℕ)*t) i
  refine ⟨⋂ j, F j,MeasurableSet.iInter fun j => (hF j).1.1,?_,?_,?_,?_⟩
  · intro X Y hx hy he
    simp only [mem_iInter]
    refine propext (forall_congr' fun j => Iff.of_eq ((hF j).2.1 X Y hx hy ?_))
    intro r hr z hz
    refine he r ⟨?_,?_⟩ z (le_trans hz (mul_le_mul_of_nonneg_left hW hR₀.le))
    · exact (le_add_of_nonneg_right (by positivity)).trans hr.1
    · have hj : ((j:ℕ):ℝ)+1 ≤ k := by exact_mod_cast j.2
      have := mul_le_mul_of_nonneg_right hj ht₀.le
      have h₂ := hr.2
      change r ≤ u+s/4
      change r ≤ u+(j:ℕ)*t+t at h₂
      linarith only [this,h₂,hkt]
  · intro X Y hx hy t' _ z _ hq he hX
    refine mem_iInter.mpr fun j => ((hF j).1.2 _ hy).mpr ?_
    exact return_increasing he hq hx hy (((hF j).1.2 _ hx).mp (mem_iInter.mp hX j))
  · have hh : p^k ≤ μ.real (⋂ j, F j) := by
      refine panel_product (u := u) hl ht₀ hp (fun j => (hF j).1.1) ?_
        (fun j => (hF j).2.2.2)
      intro j X Y hx hy hl
      exact (hF j).2.1 X Y hx hy (fun t ht z _ => hl t ht z trivial)
    refine le_trans ?_ ((pow_le_pow_left₀ (Real.exp_pos _).le ha k).trans hh)
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    nlinarith only [mul_le_mul_of_nonneg_right hk₂ hA.le]
  · intro X hx hX
    obtain ⟨q,hq,h₁,h₂,h₃,h₄⟩ := return_join (cutting X) hk fun j hj =>
      ((hF ⟨j,hj⟩).1.2 X hx).mp (mem_iInter.mp hX _)
    refine ⟨q,hkt ▸ hq,h₁,h₂,fun c hc => (h₃ c hc).trans
      (mul_le_mul_of_nonneg_left hW hR₀.le),h₄.trans (neg_le_neg ?_)⟩
    exact Lines.piece_gain hS (zero_le_one.trans hH) hk hk' (ht.trans hs')

end TetrominoDeposition.Sh.Crossing
