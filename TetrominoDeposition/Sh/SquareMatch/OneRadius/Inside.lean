/- Le Chen. The interval of common clocks outside the filling. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Leg

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma inner_eq {u : ℝ} (hu : h*r ≤ |u|) (hk : |u| ≤ r/2)
    {j : ℤ} (hj : |(j:ℝ)| < D*S.W r) (i : Bool) :
    Launch t.axis u (j,i) ↔ Launch sl.axis u (j,i) := by
  have hn : (u,(j,i)) ∉ Q := by
    intro hh
    obtain ⟨k,he⟩ := P.strip _ hh
    exact (strip_between he).1.not_ge hk
  exact (P.off _ _ hn).trans (P.inside u j i hu hk hj)

lemma room_left : 2*c.L₀+4 < D := by
  unfold Radii.L₀
  linarith [c.box.2.2.1,P.box]

lemma room_right : 2*E.bound c.K 1 < D := by linarith [c.box.2.2.2.2.1,P.box]

end Stage

def lo (r h : ℝ) := before (-(h*r))
def hi (r h : ℝ) := after (h*r)
def west (r : ℝ) := before (-(r/2))
def east (r : ℝ) := before (r/2)
def aL (r : ℝ) := before (-(7*r/16))
def aR (r : ℝ) := before (7*r/16)
def postJoin (r : ℝ) := before (r/8)

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

lemma small_h : h*r < r/16 := by
  linarith [mul_lt_mul_of_pos_right (P.short.trans_lt g.sixteenth) P.size.r_pos]

lemma hr : 0 < h*r := mul_pos P.pos P.size.r_pos

lemma inner_band {x y : Layer}
    (hxy : (west r ≤ x ∧ y ≤ lo r h) ∨ (hi r h ≤ x ∧ y ≤ east r))
    {t₀ : ℝ} (hx : x ≤ before t₀) (hy : after t₀ ≤ y) :
    h*r ≤ |t₀| ∧ |t₀| ≤ r/2 := by
  obtain ⟨a,b⟩|⟨a,b⟩ := hxy
  · have hl : -(r/2) ≤ t₀ := time_mono (a.trans hx)
    have hu : t₀ ≤ -(h*r) := time_mono (hy.trans b)
    rw [abs_of_neg (by linarith [P.hr])]
    constructor <;> linarith
  have hl : h*r ≤ t₀ := time_mono (a.trans hx)
  have hu : t₀ ≤ r/2 := time_mono (hy.trans b)
  rw [abs_of_pos (P.hr.trans_le hl)]
  exact ⟨hl,hu⟩

omit P in
lemma box_band {x : Layer} (hx : west r ≤ x) (hy : x ≤ east r) :
    nearTime (8*r) x := by
  have h₁ : -(r/2) ≤ time x := time_mono hx
  have h₂ : time x ≤ r/2 := time_mono hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma inner_orig {x y : Layer} {p : History} (hp : p.Valid X none)
    (ha : p.On none x) (hb : p.On none y) (he : x ≤ y)
    (hxy : (west r ≤ x ∧ y ≤ lo r h) ∨ (hi r h ≤ x ∧ y ≤ east r))
    {B δ η : ℝ}
    (hc : Controlled p v (8*r) (c.L₀*S.W r) B δ η) :
    Endpoints sl.axis none x y (p.site x) (p.site y) (p.restrict x y) := by
  apply Match.portion (cutting _) hp ha hb he
  intro u h₁ h₂ i
  obtain ⟨hu,hv⟩ := P.inner_band hxy h₁ h₂
  have hm : p.On none (before u) :=
    ⟨before_layer _ _,ha.2.1.trans h₁,((before_after _).le.trans h₂).trans hb.2.2⟩
  exact (P.off _ _ (fun hq => by
    obtain ⟨k,hk⟩ := P.strip _ hq
    exact (strip_between hk).1.not_ge hv)).symm.trans
      (P.inner_eq hu hv (lt_of_le_of_lt
        (hc.1 _ hm (hv.trans (by linarith [P.size.r_pos])))
        (mul_lt_mul_of_pos_right (by linarith [P.room_left,c.L₀_one]) P.hW)) i)

end Stage

end TetrominoDeposition.Sh.SquareMatch.Join
