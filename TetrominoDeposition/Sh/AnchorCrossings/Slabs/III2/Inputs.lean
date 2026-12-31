/- Le Chen. D1, III.2. Square scores and the two estimates used in the block calculation.
Adapted from Sh/Upright{Ratios,Tilted}Target. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.PartsTarget
public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Sh.AnchorTarget
public import TetrominoDeposition.Shells.TiltedTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

abbrev path := Anchor.path
def pay (p : History) : ℝ := p.steps.length
def cost (v : ℝ) (p : History) := v * p.duration - pay p
def tilted (h : ℝ) (p : History) : ℝ := pay p + h * ((p.finish : ℝ) - p.start)

structure Facts : Prop where
  agree : Anchor.PathAgreement
  layer : AnchorLayer.{u}

def field {Ω : Type*} (N : Ω → Counts) (t : Time) (h : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  score 1 (N ω) full i (Cell.initialWindow t) .output h

def Speed (g : ℝ → ℝ) : Prop :=
  (∀ h, g (-h) = g h) ∧ ConvexOn ℝ univ g ∧ 0 ≤ g 0 ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (∀ h, Cell.velocity P N (fun _ _ => (10,false)) (2*h) / 2 = g h) ∧
    ∀ h : ℝ,
      (∀ t i, Integrable (field N t h i) P) ∧
      (∀ t, (∫ ω, field N t h 0 ω ∂P) ≤ (t : ℝ) * g h) ∧
      Tendsto (fun t : Time => (∫ ω, field N t h 0 ω ∂P) / (t : ℝ)) atTop (𝓝 (g h))

def FixedTails (v : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∀ T : Time, t₀ ≤ (T : ℝ) → ∀ z : ℝ, 1 ≤ z →
        (∀ J : Set ℤ, (∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ 2 * (B T)^2) →
          P.real {ω | ∃ s : Time, s ≤ T ∧ ∃ y ∈ J, ∃ (x : ℤ) (q : ℝ),
            best 1 (N ω) full s T x y = ↑q ∧
            z * B T < q - ((T : ℝ) - s) * v + |(x : ℝ) - y| / (2 * B T)} ≤
              C * Real.exp (-(c*z))) ∧
        ∀ r : Time, r ≤ T →
          P.real {ω | z * B T < (r : ℝ) * v - field N r 0 0 ω} ≤ C * Real.exp (-(c*z))

def excess {Ω : Type*} (N : Ω → Counts) (g : ℝ → ℝ) (h : ℝ) (t : Time) (ω : Ω) : ℝ :=
  field N t h 0 ω - (t : ℝ) * g 0

def VarianceBound (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ P₀ : ℝ, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ r₁ : ℝ, S.t₀ ≤ r₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∀ (r : Time) (p : ℝ), r₁ ≤ (r : ℝ) → |p| ≤ P₀ →
          let X := excess N g (p / S.B r) (m*r)
          MemLp X 2 P ∧ variance X P ≤ C * (m : ℝ)^(2-δ) * (S.B r)^2

def MeanLimit (S : Scales) (g : ℝ → ℝ) : Prop :=
  ∀ P₀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
    ∃ r₁ : ℝ, S.t₀ ≤ r₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∀ (r : Time) (p : ℝ), r₁ ≤ (r : ℝ) → |p| ≤ P₀ →
          |(∫ ω, excess N g (p / S.B r) (m*r) ω ∂P) / (m * S.B r) -
            Tilted.gainAt S g r p| ≤ ε

lemma greatest (H : Facts.{u}) {n : Counts} (hn : good n) (t : Time) (i : ℤ) (h : ℝ) :
    IsGreatest {r | ∃ p, path n (Anchor.pre t) (Anchor.pre 0) p ∧
      p.start = i ∧ tilted h p = r} (score 1 n full i (Cell.initialWindow t) .output h) := by
  have hm := run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := i) hn (fun x => h*x)
  have ha := (H.agree n hn).2 0 t bot_le i
  rw [← (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn full i (Cell.initialWindow t) h).1]
  change IsGreatest _ (run 1 n full 0 (fun x => h*x) t i - h*i)
  constructor
  · obtain ⟨x,v,cs,hc,he⟩ := hm.1
    obtain ⟨p,hp,hi,hx,_,hv⟩ := ((ha x).1 cs v).mp hc
    change pay p = v at hv
    exact ⟨p,hp,hi,by rw [tilted,hx,hi,hv,he]; ring⟩
  rintro _ ⟨p,hp,hi,rfl⟩
  have hv := hm.2 ⟨p.finish,pay p,p.word,
    ((ha p.finish).1 _ _).mpr ⟨p,hp,hi,rfl,rfl,rfl⟩,rfl⟩
  rw [tilted,hi]
  linarith

end TetrominoDeposition.Sh.Crossing.Slab.III2
