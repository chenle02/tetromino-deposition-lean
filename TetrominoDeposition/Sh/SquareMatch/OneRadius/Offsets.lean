/- Le Chen. The four prescribed lines and their bounded square cost offsets. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Gap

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

def leadAt (S : Scales) (v r κ : ℝ) (s : Board) (q : Bool → History) (c : Bool → ℝ)
    (i : Bool) (x : ℝ) : ℝ :=
  (head v (q i) (before x) - c i - classCost s v i + κ)/S.B r

def aft (v B κ : ℝ) (p : History) (x : ℝ) : ℝ := (tail v p (before x) - κ)/B

def cls : Fin 2 → Bool := ![true,false]

def line₁ (S : Scales) (v r κ : ℝ) (sk : Board) (qk : Bool → History) (ck : Bool → ℝ)
    (z : Bool → ℝ) (i : Bool) : Datum :=
  ((qk i).site (before (-(2*r)))/S.W r,z i,-leadAt S v r κ sk qk ck i (-(2*r)))
def line₂ (S : Scales) (v r κ' : ℝ) (sl : Board) (ql : Bool → History) (cl : Bool → ℝ)
    (z : Bool → ℝ) (i : Bool) : Datum :=
  (z i,(ql i).site (before (-(r/2)))/S.W r,leadAt S v r κ' sl ql cl i (-(r/2)))
def line₃ (S : Scales) (v r κ' : ℝ) (ql : Bool → History) (z' : ℝ) : Datum :=
  ((ql true).site (before (r/2))/S.W r,z',aft v (S.B r) κ' (ql true) (r/2))
def line₄ (S : Scales) (v r κ : ℝ) (qk : Bool → History) (z' : ℝ) : Datum :=
  (z',(qk true).site (before (2*r))/S.W r,-aft v (S.B r) κ (qk true) (2*r))

def drawnLines (S : Scales) (v r κ κ' : ℝ) (sk sl : Board) (qk ql : Bool → History)
    (ck cl : Bool → ℝ) (z : Bool → ℝ) (z' : ℝ) : ∀ i : Fin 4, Fin (stripLines i) → Datum
  | 0 => fun j => line₁ S v r κ sk qk ck z (cls j)
  | 1 => fun j => line₂ S v r κ' sl ql cl z (cls j)
  | 2 => fun _ => line₃ S v r κ' ql z'
  | 3 => fun _ => line₄ S v r κ qk z'

def meetAt (J : Bool) : ℝ := cond J (-1) 1

lemma meetAt_abs (J : Bool) : |meetAt J| = 1 := by cases J <;> simp [meetAt]
def level (v : ℝ) (q : Bool → History) := tail v (q true) (after 0)

lemma lead_eq (hB : 0 < S.B r) (κ : ℝ) (i : Bool) (x : ℝ) :
    head v (q i) (before x) - c i =
      classCost s v i - κ + leadAt S v r κ s q c i x*S.B r := by
  rw [leadAt,div_mul_cancel₀ _ hB.ne']
  ring

lemma aft_eq (hB : 0 < B) (κ : ℝ) (x : ℝ) :
    tail v p (before x) = κ + aft v B κ p x*B := by
  rw [aft,div_mul_cancel₀ _ hB.ne']
  ring

lemma Outside.tail_diff (O : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
    (i : Bool) (ha : IsLayer none a) (hta : nearTime (8*r) a)
    (hb : IsLayer none b) (htb : nearTime (8*r) b) :
    |tail v (q i) a - tail v (q i) b| ≤ L*S.B r := by
  have pa := O.onBox i ha hta
  have pb := O.onBox i hb htb
  have hp := (O.wit.runs i).1.1
  rcases le_total a b with hab|hba
  · rw [tail_split hp pa pb hab,add_sub_cancel_right]
    exact ((O.controlled i).2 _ _ pa pb hab hta htb).1
  rw [abs_sub_comm,tail_split hp pb pa hba,add_sub_cancel_right]
  exact ((O.controlled i).2 _ _ pb pa hba htb hta).1

lemma datum_bounds (hB : 0 < S.B r) (hW : 0 < S.W r)
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (h2 : 2 ≤ δ*S.W r) (hs : 2*τ+2*η ≤ ξ)
    (_hη : 0 < η) {D : ℝ} (hL : L+4 ≤ D) (J : Bool) {x : ℝ} (hx : |x| ≤ 8*r)
    (_hx' : 1/16*r ≤ |x|) :
    |((q J).site (before x):ℝ)/S.W r| ≤ K ∧
      |leadAt S v r (level v q) s q c J x| ≤ D ∧
      |aft v (S.B r) (level v q) (q J) x| ≤ D := by
  have hm := h.at_cut h2 J true
  have hn := h.at_cut h2 true J
  have hf := h.tail_diff J (before_layer _ x) hx (after_layer _ _) (at_zero h.pos.1)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hf
  have hu := mul_le_mul_of_nonneg_right (show η+τ ≤ 1 by linarith [h.small.2]) hB.le
  have ht := mul_le_mul_of_nonneg_right (h.small.1.trans h.small.2) hB.le
  have hd := mul_le_mul_of_nonneg_right hL hB.le
  obtain ⟨h₁,h₂⟩ := h.cost_bounds J
  rw [full_cost (h.wit.runs J).1.1 v (before x)] at h₁ h₂
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hW,div_le_iff₀ hW]
    exact h.site J (before_layer _ x) hx
  · rw [leadAt,abs_div,abs_of_pos hB,div_le_iff₀ hB,level,abs_le]
    constructor <;> linarith
  rw [aft,abs_div,abs_of_pos hB,div_le_iff₀ hB,level,abs_le]
  constructor <;> linarith

end TetrominoDeposition.Sh.SquareMatch.Join
