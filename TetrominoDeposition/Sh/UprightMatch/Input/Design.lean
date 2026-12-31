/-
Le Chen. T:sh-order, I14c, the input of J2. The constants of the shell
tests, the meetings and the lines, and what weaker tests still give.
-/
module

public import TetrominoDeposition.Sh.UprightMatchedTarget
public import TetrominoDeposition.Sh.UprightChangesTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies Tag fillAt)
open Upright.Cuts (Data eta)

universe u

/-- The auxiliary constants and the exceptional set of IV.2. The box, the
width and the return time are those of the setting. -/
structure Design where
  E : Exchange.Match.Bounds
  Φ : Finset (ℝ × ℝ × ℝ)
  G : Set Copies
  Dc : ℝ
  D₀ : ℝ
  Hc : ℝ
  ξ : ℝ
  ξ' : ℝ
  δ : ℝ
  ε : ℝ
  e : ℝ
  τ : ℝ

/-- The parameters of W2 and W3 at the setting B. -/
def Design.at (F : Design) (B : Swap.Setting) : Parameters :=
  ⟨F.E,F.Φ,F.Dc,F.D₀,B.D,F.Hc,F.ξ,F.ξ',B.w,F.δ,F.ε,B.h,F.e,F.τ⟩

/-- R4 after choosing the two slacks and a common window. -/
def MeetingsAt (B : Swap.Setting) (F : Design) : Prop :=
  ∃ C c n₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ n₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Refill.Regime B.S B.ρ B.ζ d →
      ∃ E, Refill.Retain B.S B.ρ B.b₀ P N d C c E ∧
        ∀ ω ∈ E, ∀ o ∈ bulk d.n d.H B.ρ, (d.atCut (N ω) o).Quiet →
          (d.atCut (N ω) o).Positive → Refill.Most B.ρ d.n (1/50) fun j =>
            Refill.Tests B.S d (N ω) o (radius j) F.D₀ F.ξ F.ξ' B.w

def AllTests (B : Swap.Setting) (F : Design) (v n : ℝ) : Prop :=
  ∀ j, n ^ (1-B.ρ/2) ≤ radius j → radius j ≤ n ^ (1-B.ρ/4) →
    ∀ z ∈ F.G, z ∈ Variables.good B.U B.σ B.Z B.D j →
    ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i,
      Tested F.E F.Φ B.S v (radius j) B.h (n ^ (6 : ℝ)) (side i (assign B.S.B B.D L z))

/-- W1 in one original, at one radius. -/
def LinesAt (q : Parameters) (S : Scales) (v r : ℝ) : Prop :=
  ∀ (L R : ℝ) (X : AxisZ) (d : Data) (m : Counts) (o : Cut) (p : Bool → History)
    (a : Bool → ℝ), Passes q.E q.Φ S v r q.h R X → Sees X (Refill.system d m o) →
    Ready S r L q.τ R d m o → Witnesses d m o L p a →
    Refill.Tests S d m o r q.D₀ q.ξ q.ξ' q.w → Drawn S v r q.Dc q.δ q.ε d m o p a

/-- W1 and W3 at one radius. -/
def RadiusAt (q : Parameters) (S : Scales) (v r : ℝ) : Prop :=
  LinesAt q S v r ∧ OldWindows q S v r ∧
    ∀ σ : Fin 4 → ℝ, (∀ i, 10*q.Hc ≤ σ i) → Matches q S v r σ

structure Chosen (B : Swap.Setting) (F : Design) (M : Swap.Space) (v : ℝ) : Prop where
  tau : 0 < F.τ
  ae : ∀ᵐ x ∂M.fresh, values x ∈ F.G
  tests : ∀ᶠ n : ℝ in atTop, AllTests B F v n
  meets : MeetingsAt.{u} B F
  radii : ∃ r₀ : ℝ, B.S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → RadiusAt (F.at B) B.S v r
  range : 2 ≤ F.Dc ∧ F.Dc+3 < B.D ∧ F.δ ∈ Ioo 0 1 ∧ F.Dc+1 < F.Hc ∧ F.e ∈ Ioo 0 (F.δ/20)

section Mono

variable {S : Scales} {E : Exchange.Match.Bounds} {Φ Φ' : Finset (ℝ × ℝ × ℝ)}
  {v r h R D L τ τ' : ℝ} {d : Data} {m : Counts} {o : Cut}

lemma passes_mono {X : AxisZ} (hΦ : Φ ⊆ Φ') (h' : Passes E Φ' S v r h R X) :
    Passes E Φ S v r h R X :=
  ⟨h'.1,h'.2.1,fun o φ hφ => h'.2.2 o φ (hΦ hφ)⟩

lemma admitted_mono {Z : Copies} (hΦ : Φ ⊆ Φ') (h' : Admitted E Φ' S v r D h R Z) :
    Admitted E Φ S v r D h R Z := fun k l => passes_mono hΦ (h' k l)

lemma ready_mono (hτ : τ' ≤ τ) (hB : 0 ≤ S.B r) (hW : 0 ≤ S.W r)
    (h' : Ready S r L τ' R d m o) : Ready S r L τ R d m o := by
  have b := mul_le_mul_of_nonneg_right hτ hB
  have w := mul_le_mul_of_nonneg_right hτ hW
  exact ⟨h'.admissible,⟨h'.slack.1,h'.slack.2.trans b⟩,h'.room,h'.sites,
    fun opt ho J p c hc => ⟨(h'.options opt ho J p c hc).1.trans (by linarith),
      fun hs a ha ht => ((h'.options opt ho J p c hc).2 hs a ha ht).trans w⟩⟩

/-- A smaller slack only removes eligible pairs. -/
lemma restrict_tests {D₀ ξ ξ' a b w : ℝ} (hB : 0 ≤ S.B r) (ha : a ≤ ξ) (hb : b ≤ ξ')
    (ht : Refill.Tests S d m o r D₀ ξ ξ' w) : Refill.Tests S d m o r D₀ a b w := by
  intro J
  have mono {x y : ℝ} {p : History} (h : x ≤ y) (h1 : d.near m J (x * S.B r) p) :
      d.near m J (y * S.B r) p := by
    obtain ⟨hp,s,M,h₁,h₂,h₃⟩ := h1
    exact ⟨hp,s,M,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right h hB)⟩
  exact ⟨fun p q hp hq => (ht J).1 p q ⟨mono ha hp.1,hp.2⟩ ⟨mono ha hq.1,hq.2⟩,
    fun p q hp hq => (ht J).2 p q ⟨mono hb hp.1,hp.2⟩ ⟨mono hb hq.1,hq.2⟩⟩

/-- More tests and smaller errors keep the conclusion of W3. -/
theorem more_tests {q : Parameters} (hΦ : q.Φ ⊆ Φ') (hτ : τ' ≤ q.τ) (hB : 0 ≤ S.B r)
    (hW : 0 ≤ S.W r) (h₁ : OldWindows q S v r)
    (h₂ : ∀ σ : Fin 4 → ℝ, (∀ i, 10*q.Hc ≤ σ i) → Matches q S v r σ) :
    OldWindows {q with Φ := Φ', τ := τ'} S v r ∧
      ∀ σ : Fin 4 → ℝ, (∀ i, 10*q.Hc ≤ σ i) → Matches {q with Φ := Φ', τ := τ'} S v r σ := by
  refine ⟨fun L R X d m o hp hs hr => h₁ L R X d m o (passes_mono hΦ hp) hs
    (ready_mono hτ hB hW hr),fun σ hσ O L R Z Y f pts hP hC k l t ht => ?_⟩
  exact h₂ σ hσ O L R Z Y f pts
    ⟨admitted_mono hΦ hP.admitted,hP.sees,fun k => ready_mono hτ hB hW (hP.ready k),hP.meets,
      hP.witnesses,hP.drawn⟩
    ⟨hC.added,hC.marks,admitted_mono hΦ hC.filled,hC.lined⟩ k l t ht

end Mono

/-- R4 still holds after lowering each of the two slacks. -/
lemma reduce_most {S : Scales} {g : ℝ → ℝ} (hS : S.Physical g)
    {ρ D ξ ξ' a b w : ℝ} {d : Data} {m : Counts} {o : Cut} (ha : a ≤ ξ) (hb : b ≤ ξ')
    (h : Refill.Most ρ d.n (1/50) fun j => Refill.Tests S d m o (radius j) D ξ ξ' w) :
    Refill.Most ρ d.n (1/50) fun j => Refill.Tests S d m o (radius j) D a b w := by
  refine ⟨h.1,le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) h.2⟩
  intro j hj
  obtain ⟨hj,hbad⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,fun ht => hbad (restrict_tests
    (hS.pos _ (by unfold radius; positivity)).le ha hb ht)⟩

end TetrominoDeposition.Sh.Upright.Matching.Build
