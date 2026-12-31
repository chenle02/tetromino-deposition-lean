/-
Le Chen. T:sh-order, I14 W1. The lines of E:sh-match-2 for one original of the bar. They
are bounded, ordered with a fixed gap before the cut, and fit together at the cut. Adapted
from Sh/SquareMatch/OneRadius (Offsets, Allowed, Constants). Book, Chapter 20, E:sh-match-2.
-/
module

public import TetrominoDeposition.Sh.UprightChangesProofView
public import TetrominoDeposition.Shells.Tilted.OneInterval

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Paired

open Shells
open Anchor (pre)
open Graphical (Counts)
open Cell (AxisZ)
open Exchange (Cut moveLayer moveLayer_before)
open Exchange.Match (Bounds stripSpan stripLines)
open Shells.Variables (Scales)
open Shells.Lines (Datum Allowed)
open Refill (system)

universe u

variable {S : Scales} {v r : ℝ} {d : Cuts.Data} {m : Counts} {o : Cut}
  {q : Bool → History} {a : Bool → ℝ}

lemma face_move (d : Cuts.Data) (o : Cut) (u : ℝ) :
    moveLayer (rem d o) (face r d o u) = before (u*r) := by
  rw [face,moveLayer_before]
  congr 1
  unfold rem
  ring

lemma place_eq (J : Bool) (u : ℝ) :
    place S r d o q J u = ((shown d o (q J)).site (before (u*r)) : ℝ) / S.W r := by
  rw [shown_site,Int.cast_sub,place]

lemma rest_eq (J : Bool) (u : ℝ) : rest S v r d o q J u =
    cost v ((shown d o (q J)).restrict (before (u*r)) (before (rem d o))) / S.B r := by
  rw [rest,← shown_cost d o (q J),face_move,move_last]

lemma front_eq (J : Bool) (u : ℝ) :
    cost v ((q J).restrict (pre d.H) (face r d o u)) =
      cost v ((shown d o (q J)).restrict (before (-o.1)) (before (u*r))) := by
  rw [← shown_cost d o (q J),face_move,move_first]

/-- The bounds for the heads, tails and sites of one pair. -/
structure Drawn (S : Scales) (v r K δ ε : ℝ) (d : Cuts.Data) (m : Counts) (o : Cut)
    (q : Bool → History) (a : Bool → ℝ) : Prop where
  places : ∀ J u, |u| ≤ 8 → |place S r d o q J u| ≤ K
  tails : ∀ J u, |u| ≤ 8 → |tail S v r d o q J u| ≤ K+1
  sums : ∀ J u, |u| ≤ 8 → head S v r d m o q a J u + tail S v r d o q J u ∈ Icc 0 ε
  cut : |tail S v r d o q false 0| ≤ ε
  apart : ∀ u, -3 ≤ u → u ≤ -1/2 → place S r d o q true u + δ ≤ place S r d o q false u

lemma drawn {K τ ξ δ δ' η η' ε : ℝ} {X : AxisZ}
    (O : Pair X v r (S.W r) (S.B r) K τ ξ (before (-o.1)) (before (rem d o)) (Opens d o)
      (Windows.best (system d m o)) (fun J => shown d o (q J)) a)
    (h₁ : ∃ A, Swaps.Connections X none v r (S.W r) (S.B r) 8 K (1/16) A δ η)
    (h₂ : ∃ A, Swaps.Connections X none v r (S.W r) (S.B r) 8 K (1/16) A δ' η')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hw : 1 ≤ δ'*S.W r) (hs : η+τ < ξ) (hs' : η'+τ ≤ 1)
    (hε : η'+τ ≤ ε) (hτ : τ ≤ ε) : Drawn S v r K δ ε d m o q a := by
  have hr := O.r_pos
  have hW := O.W_pos
  have hB := O.B_pos
  obtain ⟨A,hc⟩ := h₁
  obtain ⟨A',hc'⟩ := h₂
  have hu (u : ℝ) (h : |u| ≤ 8) : |u*r| ≤ 8*r := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right h hr.le
  have h0 : before ((0:ℝ)*r) = before 0 := by rw [zero_mul]
  refine ⟨fun J u h => ?_,fun J u h => ?_,fun J u h => ?_,?_,fun u h h' => ?_⟩
  · rw [place_eq,abs_div,abs_of_pos hW,div_le_iff₀ hW]
    exact O.range J _ (hu u h)
  · rw [tail,rest_eq,rest_eq,h0,← sub_div,abs_div,abs_of_pos hB,div_le_iff₀ hB]
    exact O.tail_near hc' hδ' hw hs' J (hu u h)
  · have hb := O.cost_bounds J
    rw [cost_section (O.across J) (O.onBox J (hu u h)) v] at hb
    have ht : time (before (rem d o)) - time (before (-o.1)) = d.H := by
      change rem d o - -o.1 = _
      unfold rem
      ring
    rw [ht] at hb
    have he : head S v r d m o q a J u + tail S v r d o q J u =
        (cost v ((shown d o (q J)).restrict (before (-o.1)) (before (u*r))) +
          cost v ((shown d o (q J)).restrict (before (u*r)) (before (rem d o))) - a J -
          (v * d.H - Windows.best (system d m o) J)) / S.B r := by
      rw [head,tail,front_eq,rest_eq J u]
      ring
    rw [he]
    refine ⟨div_nonneg hb.1 hB.le,(div_le_iff₀ hB).mpr (hb.2.trans ?_)⟩
    exact mul_le_mul_of_nonneg_right hτ hB.le
  · have h₃ := O.at_cut hc' hδ' hw true false
    have h₄ := O.at_cut hc' hδ' hw false true
    have h₅ := mul_le_mul_of_nonneg_right hε hB.le
    rw [tail,rest_eq,rest_eq,h0,← sub_div,abs_div,abs_of_pos hB,div_le_iff₀ hB,abs_le]
    constructor <;> linarith
  · have hg := O.gap (x := u*r) hc hδ hs (by nlinarith) (by nlinarith)
    rw [place_eq,place_eq,div_add' _ _ _ hW.ne']
    exact div_le_div_of_nonneg_right (by linarith) hW.le

lemma Drawn.heads {K δ ε u : ℝ} (h : Drawn S v r K δ ε d m o q a) (hε : ε ≤ 1) (J : Bool)
    (hu : |u| ≤ 8) : |head S v r d m o q a J u| ≤ K+2 := by
  have h₁ := abs_le.mp (h.tails J u hu)
  have h₂ := h.sums J u hu
  rw [abs_le]
  constructor <;> linarith [h₂.1,h₂.2]

lemma mark_abs (j : Fin 2) : |mark j| = 1 := by
  unfold mark
  split <;> simp

lemma order_two {f g : Fin 2 → ℝ} {δ : ℝ} (h₁ : f 0 + δ ≤ f 1) (h₂ : g 0 + δ ≤ g 1) :
    ∀ i j : Fin 2, i < j → f i + δ ≤ f j ∧ g i + δ ≤ g j := by
  intro i j hij
  obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact ⟨h₁,h₂⟩

lemma Drawn.allowed {K δ δs ε : ℝ} (h : Drawn S v r K δ ε d m o q a) (hε : ε ≤ 1)
    (hK : 0 ≤ K) (hδ : δs ≤ δ) (hδ₁ : δs ≤ 1) (i : Fin 4) :
    Allowed (2*K+2) δs (stripSpan i) (lines S v r d m o q a i) := by
  have hp (J : Bool) (u : ℝ) (hu : |u| ≤ 8) := abs_le.mp (h.places J u hu)
  have ht (J : Bool) (u : ℝ) (hu : |u| ≤ 8) := abs_le.mp (h.tails J u hu)
  have hh (J : Bool) (u : ℝ) (hu : |u| ≤ 8) := abs_le.mp (h.heads hε J hu)
  have e₁ : |(-2:ℝ)| ≤ 8 := by norm_num [abs_le]
  have e₂ : |(-1/2:ℝ)| ≤ 8 := by norm_num [abs_le]
  have e₃ : |(1/2:ℝ)| ≤ 8 := by norm_num [abs_le]
  have e₄ : |(2:ℝ)| ≤ 8 := by norm_num [abs_le]
  have hm (j : Fin 2) : -1 ≤ mark j ∧ mark j ≤ 1 := abs_le.mp (mark_abs j).le
  have hmark : mark 0 + δs ≤ mark 1 := by norm_num [mark]; linarith
  have l₀ : left 0 = true := rfl
  have l₁ : left 1 = false := rfl
  fin_cases i
  · refine ⟨fun j => ?_,?_⟩
    · have a₁ := hp (left j) _ e₁
      have a₂ := hh (left j) _ e₁
      have a₃ := hm j
      change |place S r d o q (left j) (-2)| ≤ _ ∧ |mark j| ≤ _ ∧
        |mark j - place S r d o q (left j) (-2)| ≤ (2*K+2)*1 ∧
        |-head S v r d m o q a (left j) (-2)| ≤ _
      simp only [abs_le]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · refine order_two (f := fun j => place S r d o q (left j) (-2)) (g := mark) ?_ hmark
      have := h.apart (-2) (by norm_num) (by norm_num)
      simp only [l₀,l₁]
      linarith
  · refine ⟨fun j => ?_,?_⟩
    · have a₁ := hp (left j) _ e₂
      have a₂ := hh (left j) _ e₂
      have a₃ := hm j
      change |mark j| ≤ _ ∧ |place S r d o q (left j) (-1/2)| ≤ _ ∧
        |place S r d o q (left j) (-1/2) - mark j| ≤ (2*K+2)*(1/2) ∧
        |head S v r d m o q a (left j) (-1/2)| ≤ _
      simp only [abs_le]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · refine order_two (f := mark) (g := fun j => place S r d o q (left j) (-1/2)) hmark ?_
      have := h.apart (-1/2) (by norm_num) le_rfl
      simp only [l₀,l₁]
      linarith
  · refine ⟨fun _ => ?_,fun i j hij =>
      absurd hij (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _)⟩
    have a₁ := hp true _ e₃
    have a₂ := ht true _ e₃
    change |place S r d o q true (1/2)| ≤ _ ∧ |(0:ℝ)| ≤ _ ∧
      |0 - place S r d o q true (1/2)| ≤ (2*K+2)*(1/2) ∧ |tail S v r d o q true (1/2)| ≤ _
    simp only [abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · refine ⟨fun _ => ?_,fun i j hij =>
      absurd hij (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _)⟩
    have a₁ := hp true _ e₄
    have a₂ := ht true _ e₄
    change |(0:ℝ)| ≤ _ ∧ |place S r d o q true 2| ≤ _ ∧
      |place S r d o q true 2 - 0| ≤ (2*K+2)*1 ∧ |-tail S v r d o q true 2| ≤ _
    simp only [abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

/-- The site radius comes from the long path test at the triple (1,1,1),
the gap from the connections at accuracy ξ/4 and the match at the cut from
the connections at accuracy ε. -/
theorem lineData (paths : UprightPaths.{u}) {g : ℝ → ℝ} (hS : S.Physical g) (v : ℝ) :
    LineData S v := by
  intro E
  set K := E.C*(1+1+1)^E.k with hKdef
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le E.one (one_le_pow₀ (by norm_num))
  refine ⟨2*K+2,K,by linarith,hK,fun D₀ hD₀ ξ hξ => ?_⟩
  have hξ₀ : 0 < ξ/4 := by linarith [hξ.1]
  have hδ := E.pos K 1 (ξ/4) hK le_rfl hξ₀
  refine ⟨min (E.δ K 1 (ξ/4)) (1/2),⟨lt_min hδ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩,fun ε hε => ?_⟩
  set η := min (ε/2) (1/2) with hη
  have hη₀ : 0 < η := lt_min (by linarith) (by norm_num)
  have hη₁ : η ≤ ε/2 := min_le_left _ _
  have hη₂ : η ≤ 1/2 := min_le_right _ _
  have hδ' := E.pos K 1 η hK le_rfl hη₀
  obtain ⟨T,hT,hbig⟩ := Tilted.large_scale hS (1+1/E.δ K 1 η)
  refine ⟨{(1,1,1),(K,1,ξ/4),(K,1,η)},min (ξ/4) η,T,?_,lt_min hξ₀ hη₀,hT,?_⟩
  · intro φ hφ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hφ
    rcases hφ with rfl|rfl|rfl
    · exact ⟨le_rfl,le_rfl,one_pos⟩
    · exact ⟨hK,le_rfl,hξ₀⟩
    · exact ⟨hK,le_rfl,hη₀⟩
  intro r hr h _ L R ξ' w X d m o q a hP hX hR hw ht
  have hr₀ : 0 < r := hS.t₀_pos.trans_le (hT.trans hr)
  have hB := hbig r hr
  have hinv : 0 < 1/E.δ K 1 η := by positivity
  have hB₁ : 1 ≤ S.B r := by linarith
  have hWB : S.B r ≤ S.W r := le_self_pow₀ hB₁ two_ne_zero
  have hdW : 1 ≤ E.δ K 1 η * S.W r := by
    rw [← div_le_iff₀' hδ']
    linarith
  have t₁ := hP.2.2 none (1,1,1) (by simp)
  have t₂ := hP.2.2 none (K,1,ξ/4) (by simp)
  have t₃ := hP.2.2 none (K,1,η) (by simp)
  have hτ₁ : min (ξ/4) η ≤ ξ/4 := min_le_left _ _
  have hτ₂ : min (ξ/4) η ≤ η := min_le_right _ _
  have O := pair paths hP.1 hX hR hr₀ (hB₁.trans hWB) (zero_lt_one.trans_le hB₁) hD₀
    t₁.2.2.1 (by linarith [hξ.1]) hξ.2 hw ht
  have D := drawn (ε := min ε 1) O ⟨_,t₂.2.1⟩ ⟨_,t₃.2.1⟩ hδ.le hδ'.le hdW
    (by linarith [hξ.1]) (by linarith) (le_min (by linarith) (by linarith))
    (le_min (by linarith) (by linarith))
  have hε₁ : min ε 1 ≤ ε := min_le_left _ _
  have hε₂ : min ε 1 ≤ 1 := min_le_right _ _
  refine ⟨D.allowed hε₂ (by linarith) (min_le_left _ _)
    ((min_le_right _ _).trans (by norm_num)),D.cut.trans hε₁,fun J u hu =>
    ⟨(D.places J u hu).trans (by linarith),(D.heads hε₂ J hu).trans (by linarith),
      (D.tails J u hu).trans (by linarith),(D.sums J u hu).1,(D.sums J u hu).2.trans hε₁⟩⟩

end TetrominoDeposition.Sh.Upright.Matching.Paired
