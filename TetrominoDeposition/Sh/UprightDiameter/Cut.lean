/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(AssembleReady, Assemble, Choice, AtCut).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

section

def assemble (S : Scales) (v a M s d J K u : ℝ) (c : Layer) : Window :=
  ⟨S,v,a,s*M,s,c,u,panelLength M d s,numPanels M d,K,radius S M d s,
    M^d*S.W s,M^(eta S d),M^(J+4)⟩

private lemma faces {a b : ℝ} {c : Layer} (ha : a ≤ time c) (hb : time c ≤ b) :
    c ∈ Icc (before a) (after b) := by
  constructor
  · rcases ha.eq_or_lt with h|h
    · exact Prod.Lex.le_iff.mpr (.inr ⟨h,show (0:Fin 3) ≤ (ofLex c).2 by omega⟩)
    · exact Prod.Lex.le_iff.mpr (.inl h)
  · rcases hb.eq_or_lt with h|h
    · exact Prod.Lex.le_iff.mpr (.inr ⟨h,show (ofLex c).2 ≤ (2:Fin 3) by omega⟩)
    · exact Prod.Lex.le_iff.mpr (.inl h)

lemma assemble_window {a T p : ℝ} {c : Layer} (hc : c ∈ Icc (before a) (after (a+T)))
    (hp : 0 ≤ p) (h : p ≤ T/2) :
    ∃ u, a ≤ u ∧ u+p ≤ a+T ∧ c ∈ Icc (before u) (after (u+p)) := by
  have ha : a ≤ time c := Prod.Lex.monotone_fst _ _ hc.1
  have hb : time c ≤ a+T := Prod.Lex.monotone_fst _ _ hc.2
  by_cases he : time c + p ≤ a+T
  · exact ⟨time c,ha,he,faces le_rfl (le_add_of_nonneg_right hp)⟩
  · exact ⟨time c - p,by linarith,by linarith,faces (by linarith) (by linarith)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {M s d J Z : ℝ}

lemma assemble_ready (D : Basis Ω) (hM : 3 ≤ M) (hs : D.S.t₀ ≤ s)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J) (hZ : 1 ≤ Z)
    (hP : PowerBounds D.S M d s Z) (a K : ℝ) (c : Layer)
    (hc : c ∈ Icc (before a) (after (a+s*M))) (hl : IsLayer none c) :
    ∃ u, (assemble D.S D.v a M s d J K u c).Ready := by
  have hs' := zero_lt_one.trans_le (D.physical.t₀_ge.trans hs)
  have ht := hs'.trans_le hP.long
  have hW := power_width_pos D.physical ht
  obtain ⟨u,hleft,hright,hcut⟩ := assemble_window hc
    (mul_nonneg (Nat.cast_nonneg _) ht.le) hP.span
  refine ⟨u,hs',hP.long,hP.one,D.physical.pos s hs',hW,?_,hP.small,hP.slack,
    hP.range_le,hP.cost_le,hleft,hright,hcut,hl,?_⟩
  · have hz : 2 ≤ 2*Z := by linarith
    exact (mul_le_mul_of_nonneg_right hz hW.le).trans hP.wide
  · have hm : 1 ≤ M := by linarith
    have he : d ≤ J+4 := by linarith only [hJ,hd.2.trans_le (min_le_right _ _)]
    exact (Real.one_le_rpow hm hd.1.le).trans (Real.rpow_le_rpow_of_exponent_le hm he)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {M s d J Z H : ℝ}

private lemma budget {e : ℝ} (hM : 3 ≤ M) (hJ : 1 ≤ J) (he : e < 1) :
    (M^J + M^e)*M ≤ M^(J+4)-1 := by
  have hm : 1 ≤ M := by linarith
  have hm' := zero_lt_one.trans_le hm
  have hu := Real.one_le_rpow hm (by linarith : 0 ≤ J+1)
  have h₁ := hM.trans (Real.self_le_rpow_of_one_le hm (by norm_num : (1:ℝ) ≤ 3))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hu)
  rw [← Real.rpow_add hm',show J+1+3 = J+4 by linarith] at h₂
  rw [Real.rpow_add_one hm'.ne'] at hu h₂
  have h₃ := Real.rpow_le_rpow_of_exponent_le hm (he.le.trans hJ)
  linarith only [hu,h₂,mul_le_mul_of_nonneg_right h₃ hm'.le]

private lemma priced_start {n : ℕ} {l : Layout n} {r : Fin n → ℝ} {q : History}
    {P : History → Prop} {A U y : ℝ} (hfit : l.fits A U) (hU : U ≤ A)
    (hq : Offered P (l.price r) q y) : |(q.start:ℝ)| ≤ A := by
  obtain ⟨_,i,hi,_⟩ := scores_iff.mp hq
  cases l with
  | free site =>
    change site i = q.start at hi
    rw [← hi]
    exact hfit i
  | pairs ends =>
    change ends i = (q.start,q.finish) at hi
    have h := (hfit i).1.trans hU
    rw [hi] at h
    exact h

lemma assemble_start (D : Basis Ω) (hM : 3 ≤ M) (hs : D.S.t₀ ≤ s)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J)
    (hP : PowerBounds D.S M d s Z) (hH : H ≤ M^J) {n : ℕ} {l : Layout n}
    (hfit : l.fits (M^J * D.W (s*M)) (H*D.W (s*M))) {a K u : ℝ} {c : Layer}
    (r : Fin n → ℝ) :
    let F := assemble D.S D.v a M s d J K u c
    ∀ X q y, Offered (slab F.a F.T X) (l.price r) q y →
      |(q.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W := by
  intro F X q y hq
  have hm : 0 < M := by linarith
  have hs' := zero_lt_one.trans_le (D.physical.t₀_ge.trans hs)
  have hT := le_mul_of_one_le_right hs'.le (by linarith : 1 ≤ M)
  have hW := power_width_pos D.physical (hs'.trans_le hT)
  have hq' := priced_start hfit (mul_le_mul_of_nonneg_right hH hW.le) hq
  have hw := power_width_linear D.physical hs hT
  rw [mul_div_cancel_left₀ _ hs'.ne'] at hw
  have hw' := hw.trans (mul_le_mul_of_nonneg_left
    (power_width_mono D.physical hs' hP.long) hm.le)
  have hb := budget hM hJ (power_pos D.physical hd).2.2.2.2
  have hp := add_nonneg (Real.rpow_nonneg hm.le J) (Real.rpow_nonneg hm.le (eta D.S d))
  calc
    _ ≤ (M^J + M^(eta D.S d))*D.W (s*M) := by
      rw [add_mul]
      exact add_le_add hq' le_rfl
    _ ≤ (M^J + M^(eta D.S d))*(M*D.W (panelLength M d s)) := mul_le_mul_of_nonneg_left hw' hp
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (power_width_pos D.physical (hs'.trans_le hP.long)).le

end

section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

/-- Constants chosen before the interval, price list and cut.
K controls usable panels. H is the allowance for paired endpoints. -/
structure Choice (D : Basis Ω) where
  K : ℝ
  Z : ℝ
  p : ℝ
  t₀ : ℝ
  N : ℕ
  Z_ge : 1 ≤ Z
  p_pos : 0 < p
  t_ge : D.S.t₀ ≤ t₀
  N_pos : 0 < N
  sep : 2*Z < (N:ℝ)
  supply : ∀ F : Window, F.S = D.S → F.v = D.v → F.K = K → t₀ ≤ F.t →
    Window.Tests D F Z p ∧ Window.Rare D F

lemma Basis.has_choice : Nonempty (Choice D) := by
  obtain ⟨K,Z,p,t₀,N,_,hZ,hp,ht,hN,hn,h⟩ := D.panel_supply
  exact ⟨K,Z,p,t₀,N,hZ,hp,ht,hN,hn,h⟩

/-- Both alternatives at one deterministic cut. -/
def CutEvent (S : Scales) (a s M d : ℝ) (c : Layer) (l : Layout n) (r : Fin n → ℝ)
    (floor : Option ℝ) :=
  match floor with
  | some z => Hits a (s*M) (S.B s) l (r,z)
  | none => WideAt a (s*M) (S.B s) (M^d*S.W s) c l r

def Uncontrolled (S : Scales) (v a s M d : ℝ) (l : Layout n) (r : Fin n → ℝ)
    (X : AxisZ) :=
  ∃ q, Qualified (slab a (s*M) X) (l.price r) (S.B s) q ∧ ¬ Portions S v s (M^(eta S d)) q

structure CutReady (D : Basis Ω) (C : Choice D) (M s d J H : ℝ) : Prop where
  scale : C.t₀ ≤ s
  power : PowerBounds D.S M d s C.Z
  distance : H ≤ M^J
  allow : Allow M J d (cutExponent D.S d) C.N

lemma CutReady.threshold {D : Basis Ω} {C : Choice D} (h : CutReady D C M s d J H) :
    D.S.t₀ ≤ s := C.t_ge.trans h.scale

lemma CutReady.positive {D : Basis Ω} {C : Choice D} (h : CutReady D C M s d J H) :
    0 < M := by linarith only [h.allow.base]

lemma Choice.large {D : Basis Ω} (C : Choice D)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J) (H : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, C.t₀ ≤ s → CutReady D C M s d J H := by
  have hpos := (power_pos D.physical hd).2.1
  filter_upwards [power_bounds D.physical hd C.Z_ge,
    (tendsto_rpow_atTop (zero_lt_one.trans_le hJ)).eventually (eventually_ge_atTop H),
    allow_eventually hJ hd.1 hpos C.N_pos] with M hP hm he
  exact fun s hs => ⟨hs,hP s (C.t_ge.trans hs),hm,he⟩

end

section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

variable {C : Choice D}

lemma at_cut (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J)
    (h : CutReady D C M s d J H) (hc : c ∈ Icc (before a) (after (a+s*M)))
    (hl : IsLayer none c) (hfit : l.fits (M^J * D.W (s*M)) (H*D.W (s*M)))
    (r : Fin n → ℝ) (floor : Option ℝ)
    (ho : D.law.real {ω | Uncontrolled D.S D.v a s M d l r (D.read ω)} ≤ M^(-loss J)) :
    D.law.real {ω | CutEvent D.S a s M d c l r floor (D.read ω)} ≤
      (1+24/C.p)*M^(-cutExponent D.S d) := by
  obtain ⟨_,he,he',_⟩ := power_pos D.physical hd
  obtain ⟨u,hF⟩ := assemble_ready D h.allow.base h.threshold hd hJ C.Z_ge h.power a C.K c hc hl
  let F := assemble D.S D.v a M s d J C.K u c
  have ht : C.t₀ ≤ F.t := h.scale.trans h.power.long
  obtain ⟨htest,hr⟩ := C.supply F rfl rfl rfl ht
  have hstart := assemble_start D h.allow.base h.threshold hd hJ h.power h.distance hfit
    (a := a) (K := C.K) (u := u) (c := c) r
  have hm : (0:ℝ) < F.m := Nat.cast_pos.mpr hF.one
  have hp := mul_pos hm (Real.rpow_pos_of_pos h.positive (-cutExponent D.S d))
  have hscore := Window.finite_bound D hF htest h.power.wide C.p_pos C.N_pos
    C.sep l r floor hstart hp
  have hb := Window.bad_le D (f := l.price r) hr ho
  exact hscore.trans (Window.paid hF hJ C.N_pos he he' h.allow C.p_pos rfl h.power.large
    h.power.count h.power.tail measureReal_nonneg hb)

lemma start_layer (a : ℝ) {T : ℝ} (hT : 0 < T) :
    before a ∈ Icc (before a) (after (a+T)) :=
  ⟨le_rfl,Prod.Lex.le_iff.mpr (.inl (lt_add_of_pos_right a hT))⟩

end

end TetrominoDeposition.Sh.Upright.Priced.Core
