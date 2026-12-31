/- Le Chen. Meeting and confinement tests in cut coordinates for both lists. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Originals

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

open Vacancy (Trial)
open Shells.Variables (time_mono nearTime nearSite Visit)
open scoped NNReal

variable {s : Trial} {X : AxisZ} {a b c : Layer} {p q : History}
  {S : Scales} {v r L τ R w h D : ℝ}

open Shells.CuttingPlanarity
variable {opt : ZeroOption} {J : Bool} {m : ℤ} {x : ℝ}

variable {i j k l : ℤ} {K A δ η W B : ℝ}

open Shells.Variables (earlier before_layer after_layer)
variable {E : Match.Bounds} {Φ : Finset (ℝ × ℝ × ℝ)}

variable {ξ ξ' D₀ : ℝ} {d : Data} {n : Counts} {o : Cut}

structure Board where
  base : Trial
  axis : AxisZ

namespace Board
variable (b : Board)

def best := b.base.best
def cut := b.base.o
def rest : ℝ := b.base.rest
def hor : ℝ := b.base.T
def offered (J : Bool) (i : ℤ) (x : ℝ) : Prop :=
  ∃ k, i = (b.base.cls J).site k - b.cut.2 ∧ x = (b.base.cls J).offer k

def Runs (J : Bool) (p : History) (x : ℝ) : Prop :=
  p.Across b.axis none (first b.base) (last b.base) ∧ b.offered J p.start x

def Tame (J : Bool) (e T K : ℝ) (p : History) : Prop :=
  ∃ x : ℝ, b.Runs J p x ∧ b.best J - e ≤ x + pay p ∧
    ∀ a, p.On none a → |time a| ≤ T → |(p.site a : ℝ)| ≤ K

def Many (r W B D₀ ξ ξ' w : ℝ) : Prop :=
  ∀ (J : Bool) (p q : History),
    (b.Tame J (ξ*B) (8*r) (D₀*W) p → b.Tame J (ξ*B) (8*r) (D₀*W) q →
      ∀ u : ℝ, -(4*r) ≤ u → u+r/16 ≤ 4*r →
        ∃ c, p.MeetsAt q none c ∧ time c ∈ Icc u (u+r/16)) ∧
    (b.Tame J (ξ'*B) (8*r) (D₀*W) p → b.Tame J (ξ'*B) (8*r) (D₀*W) q →
      ∀ a, p.On none a → q.On none a → time a = 0 →
        |(p.site a : ℝ) - q.site a| ≤ w/10*W)

variable {b}
lemma runs_best (H : Around b.base b.axis) (hp : b.Runs J p x) : x + pay p ≤ b.best J := by
  obtain ⟨hp,i,hi,rfl⟩ := hp
  exact best_ge H hp J i hi

lemma nearFree (H : Around b.base b.axis) (hp : b.Runs J p x)
    (hx : b.best J - B ≤ x + pay p) (v : ℝ) : NearFree b.axis v B p := by
  refine ⟨hp.1.1,fun q hq he => ?_⟩
  rw [hp.1.2.1,hp.1.2.2] at hq
  have h : b.Runs J q x := ⟨hq,he.symm ▸ hp.2⟩
  unfold Refill.cost
  rw [same_duration hp.1 hq]
  linarith [runs_best H h]

end Board

lemma global_site (s : Trial) (p : History) (a : Layer) :
    (globalPath s p).site (s.place a) = p.site a + s.o.2 := by
  rw [place_eq,globalPath,Moments.carry_site,sub_neg_eq_add]

lemma local_age (hs : (Refill.trial d n o).Valid) (a : Layer) :
    time (moveLayer (Refill.trial d n o).rest a) = Refill.age d a - o.1 := by
  rw [Moments.time_move,rest_age hs]
  change time a + ((d.T : ℝ) - o.1) = (time a + d.T) - o.1
  ring

lemma global_on (hp : p.On none a) (s : Trial) : (globalPath s p).On none (s.place a) := by
  rw [place_eq]
  exact Moments.carry_on hp

lemma age_on (hp : (globalPath s p).On none a) : p.On none (moveLayer s.rest a) := by
  obtain ⟨b,hb,e⟩ := Moments.carry_of_on hp
  rwa [← e,moveLayer_neg']

lemma age_site (s : Trial) (p : History) (a : Layer) :
    (globalPath s p).site a = p.site (moveLayer s.rest a) + s.o.2 := by
  have h := global_site s p (moveLayer s.rest a)
  rwa [place_eq,moveLayer_neg] at h

def board (d : Data) (n : Counts) (o : Cut) (X : AxisZ) : Board :=
  ⟨Refill.trial d n o,X⟩

lemma eligible (H : Around (Refill.trial d n o) X)
    (ha : 8*r ≤ o.1) (hb : 8*r ≤ (Refill.trial d n o).rest)
    (hp : (board d n o X).Tame J B (8*r) W p) :
    d.nearWinner n (Refill.listOf d J) B (globalPath (Refill.trial d n o) p) ∧
      Refill.confined d (globalPath (Refill.trial d n o) p) o.1 (8*r) o.2 W := by
  obtain ⟨x,hp,hx,hw⟩ := hp
  have hv := Board.runs_best (b := board d n o X) H hp
  obtain ⟨hp,i,hi,rfl⟩ := hp
  have hg := H.outward le_rfl hp
  simp only [board] at hg
  rw [place_first H.1,place_last] at hg
  refine ⟨⟨hg,_,⟨i,?_,rfl⟩,?_⟩,?_⟩
  · rw [global_start,hi]
    exact sub_add_cancel _ _
  · rw [globalPath,carry_pay]
    exact ⟨sub_nonneg.mpr hv,sub_le_comm.mp hx⟩
  intro c hc
  rw [age_site,Int.cast_add]
  have hh := hc.2
  rw [← local_age H.1] at hh
  have ab := abs_le.mp hh
  have hlo : first (Refill.trial d n o) ≤ moveLayer (Refill.trial d n o).rest c :=
    Prod.Lex.toLex_mono ⟨(neg_le_neg ha).trans ab.1,by exact bot_le⟩
  have hhi : moveLayer (Refill.trial d n o).rest c ≤ last (Refill.trial d n o) :=
    Prod.Lex.toLex_mono ⟨ab.2.trans hb,by exact le_top⟩
  have Hsite := hw _ ⟨moveLayer_isLayer hc.1,hp.2.1.le.trans hlo,
    hhi.trans hp.2.2.symm.le⟩ hh
  simp only [Refill.trial,add_sub_cancel_right]
  exact Hsite

end TetrominoDeposition.Sh.SquareMatch.Join
