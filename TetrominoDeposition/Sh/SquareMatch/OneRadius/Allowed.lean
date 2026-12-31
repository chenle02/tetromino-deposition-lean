/- Le Chen. Endpoint order, slope and offset checks, adapting Exchange.MatchAllowed. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Offsets

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Shells.CuttingPlanarity
open Shells.Variables (time_mono nearTime nearSite Visit earlier before_layer after_layer)
open scoped NNReal

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η W B h D : ℝ}
  {s : Board} {q : Bool → History} {c : Bool → ℝ} {p u : History}
  {X : AxisZ} {a b : Layer} {J i : Bool} {x y : ℝ}
open Shells.Variables (on_first on_last cut_cut join_endpoints)
open Refill (cost)

lemma sites_apart (hB : 0 < S.B r) (hX : RegularAxis s.axis) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (hs : 2*τ+2*η ≤ ξ) (hτ : 0 ≤ τ)
    (hη : 0 < η) {δs : ℝ} (hδ : δs ≤ δ) {x : ℝ} (hx : -(3*r) ≤ x) (hx0 : x ≤ -(r/2)) :
    ((q true).site (before x):ℝ)/S.W r + δs ≤ ((q false).site (before x):ℝ)/S.W r := by
  have h1 := h.gap hX hs hτ hη hB hx hx0
  have h3 := mul_le_mul_of_nonneg_right hδ hW.le
  rw [div_add' _ _ _ hW.ne']
  exact div_le_div_of_nonneg_right (by linarith) hW.le

lemma fin_two_lt {i j : Fin 2} (h : i < j) : i = 0 ∧ j = 1 := by omega

theorem allowed₁ (hX : RegularAxis s.axis) (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hτ : 0 ≤ τ) (hη : 0 < η) {D δs : ℝ} (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) (hδ : δs ≤ δ)
    (hδ' : δs ≤ 2) :
    Allowed D δs 1 fun j => line₁ S v r (level v q) s q c meetAt (cls j) := by
  have hr := h.pos.1
  refine ⟨fun j => ?_,fun i j hij => ?_⟩
  · obtain ⟨b1,b2,-⟩ := datum_bounds hB hW h h2 hs hη hL (cls j) (x := -(2*r))
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
    have hK0 := (abs_nonneg _).trans b1
    have m := meetAt_abs (cls j)
    refine ⟨b1.trans (by linarith),m.trans_le (by linarith),(abs_sub _ _).trans ?_,?_⟩
    · change |meetAt (cls j)| + |((q (cls j)).site (before (-(2*r))):ℝ)/S.W r| ≤ _
      linarith
    · change |-leadAt S v r (level v q) s q c (cls j) (-(2*r))| ≤ D
      rwa [abs_neg]
  · obtain ⟨rfl,rfl⟩ := fin_two_lt hij
    exact ⟨sites_apart hB hX hW h hs hτ hη hδ (by linarith) (by linarith),
      show (-1:ℝ)+δs ≤ 1 by linarith⟩

theorem allowed₂ (hX : RegularAxis s.axis) (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hτ : 0 ≤ τ) (hη : 0 < η) {D δs : ℝ} (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) (hδ : δs ≤ δ)
    (hδ' : δs ≤ 2) :
    Allowed D δs (1/2) fun j => line₂ S v r (level v q) s q c meetAt (cls j) := by
  have hr := h.pos.1
  refine ⟨fun j => ?_,fun i j hij => ?_⟩
  · obtain ⟨b1,b2,-⟩ := datum_bounds hB hW h h2 hs hη hL (cls j) (x := -(r/2))
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
      (by rw [abs_neg,abs_of_pos (by linarith)]; linarith)
    have hK0 := (abs_nonneg _).trans b1
    have m := meetAt_abs (cls j)
    refine ⟨m.trans_le (by linarith),b1.trans (by linarith),(abs_sub _ _).trans ?_,b2⟩
    change |((q (cls j)).site (before (-(r/2))):ℝ)/S.W r| + |meetAt (cls j)| ≤ _
    linarith
  · obtain ⟨rfl,rfl⟩ := fin_two_lt hij
    exact ⟨show (-1:ℝ)+δs ≤ 1 by linarith,
      sites_apart hB hX hW h hs hτ hη hδ (by linarith) (by linarith)⟩

theorem allowed₃ (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hη : 0 < η) {D : ℝ} (δs : ℝ) (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) :
    Allowed D δs (1/2) fun _ : Fin 1 => line₃ S v r (level v q) q 0 := by
  have hr := h.pos.1
  obtain ⟨b1,-,b3⟩ := datum_bounds hB hW h h2 hs hη hL true (x := r/2)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hK0 := (abs_nonneg _).trans b1
  refine ⟨fun _ => ⟨b1.trans (by linarith),?_,?_,b3⟩,fun i j hij => absurd hij (by omega)⟩
  · change |(0:ℝ)| ≤ D
    rw [abs_zero]; linarith
  · change |0-((q true).site (before (r/2)):ℝ)/S.W r| ≤ _
    rw [zero_sub,abs_neg]; linarith

theorem allowed₄ (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (hη : 0 < η) {D : ℝ} (δs : ℝ) (hK : 2*K+2 ≤ D) (hL : L+4 ≤ D) :
    Allowed D δs 1 fun _ : Fin 1 => line₄ S v r (level v q) q 0 := by
  have hr := h.pos.1
  obtain ⟨b1,-,b3⟩ := datum_bounds hB hW h h2 hs hη hL true (x := 2*r)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hK0 := (abs_nonneg _).trans b1
  refine ⟨fun _ => ⟨?_,b1.trans (by linarith),?_,?_⟩,fun i j hij => absurd hij (by omega)⟩
  · change |(0:ℝ)| ≤ D
    rw [abs_zero]; linarith
  · change |((q true).site (before (2*r)):ℝ)/S.W r-0| ≤ _
    rw [sub_zero]; linarith
  · change |-aft v (S.B r) (level v q) (q true) (2*r)| ≤ D
    rwa [abs_neg]

end TetrominoDeposition.Sh.SquareMatch.Join
