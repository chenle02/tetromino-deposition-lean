/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: Choice, AtCut. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Setup
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab Allow PowerBounds cutExponent power_pos power_bounds allow_eventually loss)

universe u

/-- The count and all geometric and tail allowances are independent
of the reward convention. Apply the original payment lemma verbatim. -/
def Frame.geometry (F : Frame) : Diameter.Frame :=
  ⟨F.S,F.v,F.a,F.T,F.s,F.c,F.u,F.t,F.m,F.K,F.R,F.w,F.L,F.G⟩

lemma Frame.Ready.geometry {F : Frame} (h : F.Ready) : F.geometry.Ready :=
  ⟨h.s_pos,h.t_ge,h.one,h.sB,h.W_pos,h.wide,h.small,h.slack,h.range_le,h.cost_le,
    h.left,h.right,h.cut,h.layer,h.G_ge⟩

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
  have hscore := Frame.finite_bound D hF htest h.power.wide C.p_pos C.N_pos
    C.sep l r floor hstart hp
  have hb := Frame.bad_le D (f := l.price r) hr ho
  exact hscore.trans (Diameter.Frame.paid hF.geometry hJ C.N_pos he he' h.allow C.p_pos rfl h.power.large
    h.power.count h.power.tail measureReal_nonneg hb)

end TetrominoDeposition.Sh.Ramp.Cut
