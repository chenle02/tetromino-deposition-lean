/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(Prices, WideProbe, Bounds, Data, Joint).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Ordinary
import Mathlib.MeasureTheory.Measure.Prod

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

def Offered (P : History → Prop) (f : Price) (p : History) (s : ℝ) :=
  P p ∧ scored f p s

def Opt (P : History → Prop) (f : Price) (s : ℝ) :=
  IsGreatest {t | ∃ p, Offered P f p t} s

def Reached (P : History → Prop) (f : Price) := ∃ s, Opt P f s

def Qualified (P : History → Prop) (f : Price) (b : ℝ) (p : History) :=
  P p ∧ ∃ s M, scored f p s ∧ Opt P f M ∧ M - s ≤ b

variable {m : ℕ} {l : Layout m} {x y : ℤ} {s : ℝ} {p : History}
  {r : Fin m → ℝ} {P : History → Prop}

lemma scores_iff : Offered P (l.price r) p s ↔
    P p ∧ ∃ i, l.admits i p.start p.finish ∧ s = r i + pay p := by
  constructor
  · rintro ⟨hp,u,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Layout.price_iff.mp hu
    exact ⟨hp,i,hi,rfl⟩
  · rintro ⟨hp,i,hi,rfl⟩
    exact ⟨hp,_,Layout.price_iff.mpr ⟨i,hi,rfl⟩,rfl⟩

lemma maximum_iff {f : Price} :
    Opt P f s ↔ (∃ p, Offered P f p s) ∧
      ∀ q u, Offered P f q u → u ≤ s := by
  exact ⟨fun h => ⟨h.1, fun q t hq => h.2 ⟨q,hq⟩⟩,
    fun h => ⟨h.1, fun _ ⟨q,hq⟩ => h.2 q _ hq⟩⟩

lemma maximum_unique {f : Price} {u : ℝ}
    (hs : Opt P f s) (hu : Opt P f u) : s = u := by
  obtain ⟨⟨p,hp⟩,h⟩ := maximum_iff.mp hs
  obtain ⟨⟨q,hq⟩,h'⟩ := maximum_iff.mp hu
  exact le_antisymm (h' _ _ hp) (h _ _ hq)

lemma contender_at {f : Price} {b : ℝ} (hs : Opt P f s) :
    Qualified P f b p ↔ ∃ u, Offered P f p u ∧ s-u ≤ b := by
  constructor
  · rintro ⟨hp,u,t,hu,ht,hd⟩
    exact ⟨u,⟨hp,hu⟩,by rwa [maximum_unique hs ht]⟩
  · rintro ⟨u,hp,hu⟩
    exact ⟨hp.1,u,s,hp.2,hs,hu⟩

end

section

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

variable {c : Layer} {p : History} {X : AxisZ} {f : Price}

lemma contender_slab (h : Qualified (slab a T X) f b p) : slab a T X p :=
  h.1

lemma wide_at_iff {r : Fin m → ℝ} :
    WideAt a T b w c l r X ↔
    (IsLayer none c ∧ c ∈ Icc (before a) (after (a+T))) ∧
    ∃ s : ℝ, Opt (slab a T X) (l.price r) s ∧
      ∃ p u, Offered (slab a T X) (l.price r) p u ∧ s-u ≤ b ∧
      ∃ q v, Offered (slab a T X) (l.price r) q v ∧ s-v ≤ b ∧
        w < |(p.site c : ℝ) - q.site c| := by
  constructor
  · rintro ⟨p,q,hp,hq,hc,_,hw⟩
    obtain ⟨hv,u,s,hp,hm,hu⟩ := hp
    have hp : Offered (slab a T X) (l.price r) p u := ⟨hv,hp⟩
    obtain ⟨v,hq,hv⟩ := (contender_at hm).mp hq
    exact ⟨(slab_on hp.1).mp hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
  · rintro ⟨hc,s,hm,p,u,hp,hu,q,v,hq,hv,hw⟩
    exact ⟨p,q,(contender_at hm).mpr ⟨u,hp,hu⟩,(contender_at hm).mpr ⟨v,hq,hv⟩,
      (slab_on hp.1).mpr hc,(slab_on hq.1).mpr hc,hw⟩

lemma wide_probe_iff (hX : RegularAxis X) {r : Fin m → ℝ} :
    Wide a T b w l r X ↔
      ∃ j, WideAt a T b w (probe (before a) (after (a+T)) j X) l r X := by
  constructor
  · rintro ⟨c,p,q,hp,hq,hc,_,hw⟩
    have h₁ := contender_slab hp
    have h₂ := contender_slab hq
    have hd := (slab_on h₁).mp hc
    obtain ⟨j,hj,h₃,h₄,he,he'⟩ := probe_pair hX h₁.1 h₂.1 (.inl rfl) hd.2.1 (after (a+T))
    exact ⟨j,p,q,hp,hq,(slab_on h₁).mpr ⟨hj,h₃,h₄.trans hd.2.2⟩,
      (slab_on h₂).mpr ⟨hj,h₃,h₄.trans hd.2.2⟩,by rwa [he,he']⟩
  · exact fun ⟨_,h⟩ => ⟨_,h⟩

end

section

/-- One exponent and one constant precede the duration, translate,
list, prices, and interval endpoint. -/
def SmallBound (μ : Measure AxisZ) (S : Scales) (P K κ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    let s := T^(1-κ)
    ∀ a : ℝ, ∀ m : ℕ, ∀ l : Layout m, l.fits (T^P) (K*S.W T) →
      Diameter.Uniform μ (C*T^(-c)) (Hits a T (S.B s) l) ∧
      Diameter.Uniform μ (C*T^(-c)) (Wide a T (S.B s) (T^(-c)*S.W T) l)

/-- One deterministic cut. The duration threshold may depend on M. -/
def CutBound (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ d ∈ Ioo (0:ℝ) (min S.a (1/4)), ∃ C : ℝ, 0 < C ∧
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      let s := T/M
      ∀ a : ℝ, ∀ c ∈ Icc (before a) (after (a+T)), IsLayer none c →
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (Layout.pairs ends).fits 0 (K*S.W T) →
        Diameter.Uniform μ (C*(M:ℝ)^(-cutExponent S d))
          (WideAt a T (S.B s) ((M:ℝ)^d*S.W s) c (.pairs ends))

/-- Every layer with a tolerance in units of the large scale. -/
def LayersBound (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → 0 < δ →
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∀ a : ℝ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (Layout.pairs ends).fits 0 (K*S.W T) →
        Diameter.Uniform μ δ (Wide a T ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) (.pairs ends))

end

section

universe u

/-- A pair of samples and the line estimates on it. The proof uses
only the cutting and search parts of the S0 supplier boundary. -/
structure Basis (Ω : Type u) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  read : Ω → AxisZ
  meas : Measurable read
  vel : ℝ → ℝ
  S : Scales
  physical : S.Physical vel
  clocks : ClockLaw (law.map read)
  gain : ConfinedGain (law.map read) S (vel 0)
  ordinary : Ordinary law read S (vel 0)
  bins : Bins law read S (vel 0)
  support : ∀ᵐ ω ∂law, RegularAxis (read ω) ∧ FiniteSearch (read ω)
  cut : ∀ X, RegularAxis X → Cutting X

namespace Basis

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)

attribute [instance] prob

abbrev v : ℝ := D.vel 0
abbrev μ := D.law.map D.read
abbrev B : ℝ → ℝ := D.S.B
abbrev W : ℝ → ℝ := D.S.W

instance : IsProbabilityMeasure D.μ := (Measure.isProbabilityMeasure_map_iff D.meas.aemeasurable).mpr inferInstance

lemma transport {E : Set AxisZ} (h : MeasurableSet E) :
    D.μ.real E = D.law.real {ω | D.read ω ∈ E} :=
  congrArg ENNReal.toReal (Measure.map_apply D.meas h)

end Basis

end

section

variable {Z : Type} [MeasurableSpace Z] {E : Z → AxisZ → Prop} {c : ℝ}

universe u

namespace Basis

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)

lemma uniform (he : Joint E) (hc : 0 ≤ c)
    (h : ∀ z, D.law.real {ω | E z (D.read ω)} ≤ c) : Diameter.Uniform D.μ c E := by
  obtain ⟨A,hA,ha⟩ := he
  have hu (z : Z) : D.μ.real {X | (z,X) ∈ A} ≤ c := by
    have hm : MeasurableSet {X | (z,X) ∈ A} := hA.preimage measurable_prodMk_left
    rw [D.transport hm]
    refine le_trans ?_ (h z)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hω
    exact (ha (D.read ω) hω.1 hω.2 z).mp
  exact ⟨A,hA,ha,hu,fun ν _ => joint_product hA hc hu ν⟩

end Basis

end

end TetrominoDeposition.Sh.Upright.Priced.Core
