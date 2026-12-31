/-
Le Chen. Uniform parameters for the comparison at a cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Assemble
public import TetrominoDeposition.Shells.Diameter.Paid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Data Ω)
  {F : Frame} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

/-- Constants chosen before the interval, price list and cut.
K controls usable panels. H is the allowance for paired endpoints. -/
structure Choice (D : Data Ω) where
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
  supply : ∀ F : Frame, F.S = D.S → F.v = D.v → F.K = K → t₀ ≤ F.t →
    Frame.Tests D F Z p ∧ Frame.Rare D F

lemma Data.has_choice : Nonempty (Choice D) := by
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
  ∃ q, Contender (slab a (s*M) X) (l.price r) (S.B s) q ∧ ¬ RangeCost S v s (M^(eta S d)) q

structure CutReady (D : Data Ω) (C : Choice D) (M s d J H : ℝ) : Prop where
  scale : C.t₀ ≤ s
  power : PowerBounds D.S M d s C.Z
  distance : H ≤ M^J
  allow : Allow M J d (cutExponent D.S d) C.N

lemma CutReady.threshold {D : Data Ω} {C : Choice D} (h : CutReady D C M s d J H) :
    D.S.t₀ ≤ s := C.t_ge.trans h.scale

lemma CutReady.positive {D : Data Ω} {C : Choice D} (h : CutReady D C M s d J H) :
    0 < M := by linarith only [h.allow.base]

lemma Choice.large {D : Data Ω} (C : Choice D)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J) (H : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, C.t₀ ≤ s → CutReady D C M s d J H := by
  have hpos := (power_pos D.physical hd).2.1
  filter_upwards [power_bounds D.physical hd C.Z_ge,
    (tendsto_rpow_atTop (zero_lt_one.trans_le hJ)).eventually (eventually_ge_atTop H),
    allow_eventually hJ hd.1 hpos C.N_pos] with M hP hm he
  exact fun s hs => ⟨hs,hP s (C.t_ge.trans hs),hm,he⟩

end TetrominoDeposition.Shells.Diameter
