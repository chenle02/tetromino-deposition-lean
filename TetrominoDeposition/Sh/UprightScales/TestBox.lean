/-
Le Chen. I4a, following SQ1 Q4b. From endpoint tests to the simultaneous upper tail,
Chapter 20. Adapted for the anchor field from this project's Ages modules, BoxOrder,
BoxTransfer, RiseInterval, FullBoxInterval, FullBox, MissedCross, GridCross, GridPair,
BoxEstimate. Adapted from Sh/Scales/TestBox.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestLower
public import TetrominoDeposition.Sh.UprightScales.TiltOrder
public import TetrominoDeposition.Ages.CrossBudget
public import TetrominoDeposition.Ages.GridPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (rise_cover firstOn stop_compare crossCost crossCost_nonneg
  crossSum suffixGrid_bounds zero_mem_suffixGrid)

def OneSite {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) (r w V K ε : ℝ) : Prop :=
  (∀ a : ℝ, ∀ i : ℤ, X.law.real {ω | K < X.score a r w i ω - r*V} ≤ ε) ∧
  ∀ p ∈ Icc 0 r, ∀ a : ℝ, ∀ i : ℤ,
    X.law.real {ω | X.score a p w i ω - p*V < -K} ≤ 2/3

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u v l : ℝ} {i j y : ℤ}

/-- Restoring the affine term gives the physical flow up to scaling and drift. -/
lemma score_affine (hn : good (X.N ω)) (a p u : ℝ) (y : ℤ) :
    X.score a p u y ω + u * y =
      run (3/4) (X.N ω) full (X.slab a p).val.1 (fun x => u * x) (X.slab a p).val.2 y := by
  rw [score,← Sh.incoming hn,sub_add_cancel]

lemma score_order (hn : good (X.N ω)) (a p : ℝ) (huv : u ≤ v) :
    Monotone fun y : ℤ =>
      (X.score a p v y ω + v*y) - (X.score a p u y ω + u*y) := by
  simp only [score_affine hn]
  refine run_difference (3/4) full hn (X.slab a p).property ?_
  intro i j hij
  simp only [← sub_mul]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hij) (sub_nonneg.mpr huv)

lemma score_transfer_right (hn : good (X.N ω)) (a p u : ℝ) (hl : 0 ≤ l) (hy : y ≤ j) :
    X.score a p (u+l) y ω ≤ X.score a p (u+l) j ω +
      (X.score a p u y ω - X.score a p u j ω) + l*((j : ℝ)-y) := by
  have h := score_order hn a p (show u ≤ u+l from le_add_of_nonneg_right hl) hy
  linarith only [h]

lemma score_transfer_left (hn : good (X.N ω)) (a p u : ℝ) (hl : 0 ≤ l) (hy : i ≤ y) :
    X.score a p (u-l) y ω ≤ X.score a p (u-l) i ω +
      (X.score a p u y ω - X.score a p u i ω) + l*((y : ℝ)-i) := by
  have h := score_order hn a p (sub_le_self u hl) hy
  linarith only [h]

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a p u v l ξ B N H q : ℝ} {i j x y : ℤ}

/-- The central rise and the cost of restoring the slope are each at most B. -/
lemma box_transfer (hn : good (X.N ω)) (hl : 0 ≤ l) (hw : l*((j : ℝ)-i) ≤ B)
    (hup : ∀ y ∈ Icc i j, X.score a p u y ω ≤ p*v + B/2)
    (hi : p*v - B/2 ≤ X.score a p u i ω) (hj : p*v - B/2 ≤ X.score a p u j ω)
    (hplus : X.score a p (u+l) j ω - p*v - l*ξ*p ≤ B)
    (hminus : X.score a p (u-l) i ω - p*v + l*ξ*p ≤ B) :
    ∀ y ∈ Icc i j, X.score a p (u+l) y ω - p*v - l*ξ*p ≤ 3*B ∧
      X.score a p (u-l) y ω - p*v + l*ξ*p ≤ 3*B := by
  intro y hy
  have hiy : (i : ℝ) ≤ y := Int.cast_le.mpr hy.1
  have hyj : (y : ℝ) ≤ j := Int.cast_le.mpr hy.2
  have hr : l*((j : ℝ)-y) ≤ B :=
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hiy) hl).trans hw
  have hs : l*((y : ℝ)-i) ≤ B :=
    (mul_le_mul_of_nonneg_left (sub_le_sub hyj le_rfl) hl).trans hw
  constructor
  · linarith only [score_transfer_right hn a p u hl hy.2,hr,hj,hplus,hup y hy]
  · linarith only [score_transfer_left hn a p u hl hy.1,hs,hi,hminus,hup y hy]

/-- A box of diameter at most N times H/l, with the common central speed. -/
lemma box_transfer_scaled (hn : good (X.N ω)) (hl : 0 < l) (hw : (j : ℝ)-i ≤ N*(H/l))
    (hup : ∀ y ∈ Icc i j, X.score a p u y ω ≤ p*X.speed u + N*H/2)
    (hi : p*X.speed u - N*H/2 ≤ X.score a p u i ω)
    (hj : p*X.speed u - N*H/2 ≤ X.score a p u j ω)
    (hplus : X.score a p (u+l) j ω - p*X.speed u - l*ξ*p ≤ N*H)
    (hminus : X.score a p (u-l) i ω - p*X.speed u + l*ξ*p ≤ N*H) :
    ∀ y ∈ Icc i j, X.score a p (u+l) y ω - p*X.speed u - l*ξ*p ≤ 3*N*H ∧
      X.score a p (u-l) y ω - p*X.speed u + l*ξ*p ≤ 3*N*H := by
  have hb : l*((j : ℝ)-i) ≤ N*H := by
    rw [mul_comm,← le_div_iff₀ hl,mul_div_assoc]
    exact hw
  simpa only [mul_assoc] using box_transfer hn hl.le hb hup hi hj hplus hminus

end

section

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)
  {η u r l H : ℝ} {N : ℕ} {i j : ℤ}

/-- One event over all the sites, with no independence between test intervals. -/
lemma rise_interval (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hl : 0 < l) (hH : 0 < H) (hN : 0 < N) (a : ℝ)
    (hw : (j:ℝ) - i ≤ N*(H/l)) :
    X.law.real {ω | ∃ y ∈ Icc i j,
      r * X.speed u + N*H/2 < X.score a r u y ω} ≤ 4*((N:ℝ)+1)/(N:ℝ)^2 := by
  let E (k : ℕ) := {ω | ∃ z : ℤ, |(z:ℝ)| ≤ H/l ∧
    r * X.speed u + N*H/2 < X.score a r u (z + (i + ⌈(k:ℝ)*(H/l)⌉)) ω}
  have hb (k : ℕ) : X.law.real (E k) ≤ 4/(N:ℝ)^2 :=
    X.rise_tail h ht hH (Nat.cast_pos.mpr hN) a (i + ⌈(k:ℝ)*(H/l)⌉)
  refine (measureReal_mono ?_ (measure_ne_top X.law _)).trans
    ((measureReal_biUnion_finset_le (Finset.range (N+1)) E).trans ?_)
  · rintro ω ⟨y,hy,he⟩
    obtain ⟨k,hk,z,hz,rfl⟩ := rise_cover (div_pos hH hl) hw hy
    exact mem_iUnion₂.mpr ⟨k,hk,z,hz,he⟩
  · refine (Finset.sum_le_sum (fun k _ => hb k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma shortfall_endpoint (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hH : 0 < H) (hN : 0 < N) (a : ℝ) (y : ℤ) :
    X.law.real {ω | X.score a r u y ω < r * X.speed u - N*H/2} ≤ 2/(N:ℝ) :=
  X.shortfall_tail h ht hH (Nat.cast_pos.mpr hN) (right_mem_Icc.mpr hr) a y

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r l H η δ ξ : ℝ} {N : ℕ} {i j : ℤ}

/-- The right endpoint controls the plus sign and the left controls the
minus sign. Both use the same event for the central scores. -/
lemma full_box_interval (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N)
    (hp : X.OneSite r (u+l) (X.speed u + l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u - l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) (a : ℝ) (hw : (j:ℝ)-i ≤ N*(H/l)) :
    X.law.real {ω | ∃ y ∈ Icc i j,
      3*(N*H) < X.score a r (u+l) y ω - r*(X.speed u + l*ξ) ∨
      3*(N*H) < X.score a r (u-l) y ω - r*(X.speed u - l*ξ)} ≤
    4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ := by
  let R := {ω | ∃ y ∈ Icc i j, r * X.speed u + N*H/2 < X.score a r u y ω}
  let E := fun x => {ω | X.score a r u x ω < r * X.speed u - N*H/2}
  let P := {ω | 65*(H/δ) < X.score a r (u+l) j ω - r*(X.speed u + l*ξ)}
  let M := {ω | 65*(H/δ) < X.score a r (u-l) i ω - r*(X.speed u - l*ξ)}
  have hE : X.law.real (E i ∪ E j) ≤ 4/(N:ℝ) := by
    have he := X.shortfall_endpoint h ht hr hH hN a
    exact (measureReal_union_le _ _).trans ((add_le_add (he i) (he j)).trans_eq (by ring))
  have hPM : X.law.real (P ∪ M) ≤ 6*δ := by
    exact (measureReal_union_le _ _).trans
      ((add_le_add (hp.1 a j) (hm.1 a i)).trans_eq (by ring))
  have hex : X.law.real (R ∪ (E i ∪ E j) ∪ (P ∪ M)) ≤
      4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ :=
    (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (X.rise_interval h ht hl hH hN a hw) hE))
      hPM)
  refine le_trans ?_ hex
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [(h.1.1.2 Ω X.law X.N X.clocks).mono fun _ hω => hω.1] with ω hn
  rintro ⟨y,hy,hy'⟩
  by_contra he
  simp only [R, E, P, M, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at he
  have hplus := he.2.1.trans hb
  have hminus := he.2.2.trans hb
  have hz := box_transfer_scaled (X := X) (ξ := ξ) hn hl hw he.1.1 he.1.2.1 he.1.2.2
    (by linarith only [hplus]) (by linarith only [hminus]) y hy
  rcases hy' with h₁ | h₂
  · linarith only [h₁,hz.1]
  · linarith only [h₂,hz.2]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r l H η δ ξ w V : ℝ} {N : ℕ}

lemma full_box_pair (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N)
    (hp : X.OneSite r (u+l) (X.speed u + l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u - l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) (a : ℝ) (F : Finset ℤ)
    (hw : ∀ i ∈ F, ∀ j ∈ F, (j:ℝ)-i ≤ N*(H/l)) :
    X.law.real {ω | ∃ y ∈ F,
      3*(N*H) < X.score a r (u+l) y ω - r*(X.speed u + l*ξ) ∨
      3*(N*H) < X.score a r (u-l) y ω - r*(X.speed u - l*ξ)} ≤
    4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ := by
  have he : ∃ i j : ℤ, (j:ℝ)-i ≤ N*(H/l) ∧ ∀ y ∈ F, y ∈ Icc i j := by
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨0,0,?_,by simp [hF]⟩
      rw [sub_self]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hH.le hl.le)
    · exact ⟨F.min' hF, F.max' hF, hw _ (F.min'_mem hF) _ (F.max'_mem hF),
        fun y hy => ⟨F.min'_le y hy, F.le_max' y hy⟩⟩
  obtain ⟨i,j,hij,hsub⟩ := he
  refine (measureReal_mono ?_).trans (full_box_interval h ht hr hl hH hN hp hm hb a hij)
  rintro ω ⟨y,hy,hy'⟩
  exact ⟨y,hsub y hy,hy'⟩

/-- Read either of the two tilted scores with its own linear centring. -/
lemma full_box (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N)
    (hp : X.OneSite r (u+l) (X.speed u + l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u - l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) (a : ℝ) (F : Finset ℤ)
    (hw : ∀ i ∈ F, ∀ j ∈ F, (j:ℝ)-i ≤ N*(H/l))
    (hs : (w = u+l ∧ V = X.speed u + l*ξ) ∨ (w = u-l ∧ V = X.speed u - l*ξ)) :
    X.law.real {ω | ∃ y ∈ F, 3*(N*H) < X.score a r w y ω - r*V} ≤
      4*((N:ℝ)+1)/(N:ℝ)^2 + 4/(N:ℝ) + 6*δ := by
  refine (measureReal_mono ?_).trans (full_box_pair h ht hr hl hH hN hp hm hb a F hw)
  rintro ω ⟨y,hy,hy'⟩
  refine ⟨y,hy,?_⟩
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl hy'
  · exact Or.inr hy'

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {e r w V B K ε p : ℝ} {F : Finset ℤ} {A : Set Ω}

lemma missed_cross (h : LineInput.{v}) (hk : X.KernelInput)
    (ho : X.OneSite r w V K ε) (hB : 0 < B) (hK : K ≤ B)
    (he : r ≤ e) (hp : p ∈ Icc 0 r)
    (ha : X.Reads (X.future (e-p)) A) (hs : A ⊆ X.highAt e w V (5*B) F p) :
    X.law.real (A ∩ (X.highAt e w V (3*B) F r)ᶜ) ≤ 2/3 * X.law.real A := by
  let L := fun x => {ω | X.score (e-r) (r-p) w x ω - (r-p)*V ≤ - (2*B)}
  have hr := sub_nonneg.mpr hp.2
  have hi := sub_nonneg.mpr he
  have ht := sub_nonneg.mpr (hp.2.trans he)
  have hL (x : ℤ) : X.Reads (X.past (e-p)) (L x) := by
    have hv := X.past_sees h hi hr (show e-r+(r-p) ≤ e-p by linarith)
    have hm := hv.score hk hi hr w x (fun b => -(2*B) < b - (r-p)*V)
      (fun _ _ h₁ h₂ => h₂.trans_le (sub_le_sub h₁ le_rfl))
    refine hm.compl.congr (Eventually.of_forall fun ω => ?_)
    simp only [L,mem_ofPred_eq,mem_compl_iff,not_lt]
  refine picked_prefix h ha
    (hitFrom_reads (X.future_sees h hk ht le_rfl p) hk ⟨hp.1,hp.2.trans he⟩ w V (5*B) F)
    hL ?_ ?_ ?_
  · filter_upwards [hk.1] with ω hω hA
    obtain ⟨y,hy,hy'⟩ := hs hA
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 (e-p) p w y
    exact ⟨x,y,hy,_,hx,hy'⟩
  · filter_upwards [hk.1] with ω hω _ hd x hx
    obtain ⟨y,hy,b,hb,hb'⟩ := hx
    have h₁ : X.score (e-r) r w y ω - r*V ≤ 3*B :=
      le_of_not_gt fun hz => hd ⟨y,hy,hz⟩
    change X.score (e-r) (r-p) w x ω - (r-p)*V ≤ - (2*B)
    linarith only [h₁,hb',hb.extend_suffix hω.1 hω.2 hp.1 hp.2 he]
  intro x
  refine (measureReal_mono ?_).trans (ho.2 _ ⟨hr,sub_le_self _ hp.1⟩ (e-r) x)
  intro ω hω
  change X.score (e-r) (r-p) w x ω - (r-p)*V ≤ - (2*B) at hω
  change X.score (e-r) (r-p) w x ω - (r-p)*V < -K
  linarith only [hK,hω,hB]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {G : Finset ℝ} {w V e r K B ε Q : ℝ} {F : Finset ℤ}

lemma grid_cross (h : LineInput.{v}) (hk : X.KernelInput)
    (ho : X.OneSite r w V K ε) (hB : 0 < B) (hK : K ≤ B)
    (hr : 0 ≤ r) (he : 0 ≤ e)
    (hg : ∀ p ∈ G, p ∈ Icc 0 e) (hs : ∀ p ∈ G, p ≤ r)
    (hf : ∀ a, X.law.real {ω | ∃ y ∈ F, 3*B < X.score a r w y ω - r*V} ≤ Q) :
    X.law.real (⋃ p : G, X.highAt e w V (5*B) F p) ≤ 3*Q := by
  rw [X.cross_law h hg hr]
  let A := fun p : G => X.highAt (e+r) w V (5*B) F p
  let D := X.highAt (e+r) w V (3*B) F r
  have hge (p) (hp : p ∈ G) : p ∈ Icc (0:ℝ) (e+r) :=
    ⟨(hg _ hp).1,(hg _ hp).2.trans (le_add_of_nonneg_right hr)⟩
  have hm (p : G) : X.Reads (X.future (e+r-p)) (firstOn A p) :=
    firstHigh_reads h hk hge w V (5*B) F p
  have hn (p : G) := (hm p).nullSet (X.clock_cut h _).2.1
  have hc (p : G) :
      X.law.real (firstOn A p ∩ Dᶜ) ≤ 2/3 * X.law.real (firstOn A p) :=
    missed_cross h hk ho hB hK (le_add_of_nonneg_left he)
      ⟨(hg _ p.property).1,hs _ p.property⟩ (hm p) (fun _ h' => h'.1)
  have ht := stop_compare hn hc
  have hd : X.law.real D ≤ Q := hf (e+r-r)
  change X.law.real (⋃ p, A p) ≤ 3*Q
  linarith only [ht,hd]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u l r H η δ ξ : ℝ} {N : ℕ}

lemma grid_pair (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hl : 0 < l) (hH : 0 < H) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hp : X.OneSite r (u+l) (X.speed u+l*ξ) (65*(H/δ)) (3*δ))
    (hm : X.OneSite r (u-l) (X.speed u-l*ξ) (65*(H/δ)) (3*δ))
    (hb : 65*(H/δ) ≤ N*H) :
    X.GridBound u r l ξ (N*H) (3/2 * crossCost δ N) := by
  intro e G hg hs F hF
  by_cases he : 0 ≤ e
  · have hw (i) (hi : i ∈ F) (j) (hj : j ∈ F) : (j:ℝ)-i ≤ N*(H/l) := by
      rw [← mul_div_assoc]
      exact hF _ hj _ hi
    have hB : 0 < (N:ℝ)*H := mul_pos (Nat.cast_pos.mpr hN) hH
    have h₁ := grid_cross h hk hp hB hb hr he hg hs
      (fun a => full_box h ht hr hl hH hN hp hm hb a F hw (.inl ⟨rfl,rfl⟩))
    have h₂ := grid_cross h hk hm hB hb hr he hg hs
      (fun a => full_box h ht hr hl hH hN hp hm hb a F hw (.inr ⟨rfl,rfl⟩))
    unfold crossAt crossCost
    rw [iUnion_union_distrib]
    exact (measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hem : IsEmpty ↥G := ⟨fun p => he ((hg p p.property).1.trans (hg p p.property).2)⟩
  rw [iUnion_of_empty,measureReal_empty]
  exact mul_nonneg (by norm_num) (crossCost_nonneg hδ N)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r l ξ B ε : ℝ}

lemma box_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : X.GridBound u r l ξ B ε) (hc : ε * Real.exp 7 * crossSum 1 ≤ 1)
    (hl : 0 < l) (hB : 4 ≤ B) (hp : |u+l| ≤ 2) (hm : |u-l| ≤ 2) :
    X.BoxTail u r l ξ B := by
  intro e s hs he z F hF
  refine grid_limit h hk hs.1 he hp hm hB fun n =>
    safe_tail h hk hg hc hl (by linarith only [hB]) ?_ ?_ (zero_mem_suffixGrid s n) hF z
  · intro p h'
    have h₁ := suffixGrid_bounds hs.1 h'
    exact ⟨h₁.1,h₁.2.trans he⟩
  · exact fun _ hp' => (suffixGrid_bounds hs.1 hp').2.trans hs.2

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
