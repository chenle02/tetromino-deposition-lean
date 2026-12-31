/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchOuter.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Compare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {q u w : History} {a a₀ b : Layer} {c' g v : ℝ} {i y z : ℤ}

/-- A connecting piece between ends that are near in time and in space to those of a
given piece, at nearly its cost. -/
theorem connect_near {X : Cell.AxisZ} {ρ W B T K gap L δ η : ℝ} {a c a' c' : Layer}
    {i y i' y' : ℤ} {p : History} (hC : Swaps.Connections X none v ρ W B T K gap L δ η)
    (h1 : Separated none ρ W T K gap a c i y) (h2 : Separated none ρ W T K gap a' c' i' y')
    (ha : |time a - time a'| ≤ δ*ρ) (hc : |time c - time c'| ≤ δ*ρ)
    (hi : |(i:ℝ) - i'| ≤ δ*W) (hy : |(y:ℝ) - y'| ≤ δ*W) (hp : Endpoints X none a c i y p) :
    ∃ r, Endpoints X none a' c' i' y' r ∧ (cost v r) ≤ (cost v p) + η*B := by
  obtain ⟨⟨m,hm,_⟩,hcont⟩ := hC a c i y h1
  obtain ⟨⟨m',hm',_⟩,_⟩ := hC a' c' i' y' h2
  have hd := hcont (.inl rfl) a' c' i' y' h2 (.inl rfl) ha hc hi hy m m' hm hm'
  obtain ⟨_,_,_,h⟩ := hm
  obtain ⟨r,hr,e',_⟩ := hm'
  refine ⟨r,hr,?_⟩
  have h3 := h p hp
  rw [e']
  linarith [(abs_le.mp hd).1]

/-- The prefix. It ends at the layer a, near the witness q at a₀, and is completed along
q from b on. Every such completion has slack at least x. The normalized costs P and Q of
q at a₀ have a sum of at most ζ. -/
theorem prefix_low (hc : Cutting s.axis)
    (hu : Endpoints s.axis none (before (-s.cut.1)) a i y u) (hq : s.Runs none J' q c')
    (q1 : q.On none a₀) (q2 : q.On none b) (hab : a₀ ≤ b)
    {ρ W B T K gap L δ η x κ P Q ζ : ℝ}
    (hx : ∀ r, Endpoints s.axis none a b y (q.site b) r →
      g + ((pay u) + (pay r) + (pay (q.restrict b q.last))) ≤ (Windows.best s J) - x*B)
    (hC : Swaps.Connections s.axis none v ρ W B T K gap L δ η)
    (h1 : Separated none ρ W T K gap a₀ b (q.site a₀) (q.site b))
    (h2 : Separated none ρ W T K gap a b y (q.site b))
    (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W) (ht : |time a₀ - time a| ≤ δ*ρ)
    (hy : |(q.site a₀:ℝ) - y| ≤ δ*W)
    (hQ : (cost v (q.restrict a₀ q.last)) ≤ κ + Q*B) (hPQ : (P+Q)*B ≤ ζ*B) :
    classCost s v J - κ + (P + x - (η+ζ))*B ≤ (cost v u) - g := by
  obtain ⟨r,hr,cr⟩ := connect_near hC h1 h2 ht (by simpa using hδ) hy (by simpa using hw)
    (cut_endpoints hc hq.1.1 q1 q2 hab)
  have h3 := hx r hr
  have h4 := cut_cost hc hq.1.1 q1 q2 (on_last hq.1.1) hab q2.2.2 v
  have e1 : (cost v u) = v*(time a + s.cut.1) - (pay u) := by
    rw [cost,History.duration,hu.1.2.1,hu.1.2.2]
    change v*(time a - -s.cut.1) - _ = _
    ring
  have e2 : (cost v r) = v*(time b - time a) - (pay r) := by
    rw [cost,History.duration,hr.1.2.1,hr.1.2.2]
  have e3 : (cost v (q.restrict b q.last)) = v*(s.rest - time b) - (pay (q.restrict b q.last)) := by
    rw [cost,History.duration]
    change v*(time q.last - time b) - _ = _
    rw [hq.1.2.2]
    rfl
  rw [classCost]
  linarith

/-- The suffix. It starts at the layer a, near the witness q at a₀, and the witness is
followed up to b. -/
theorem suffix_low (hA : (Able s)) (hc : Cutting s.axis)
    (hw : Endpoints s.axis none a (before s.rest) y z w) (hq : s.Runs none J' q c')
    (q1 : q.On none b) (q2 : q.On none a₀) (hba : b ≤ a₀) {ρ W B T K gap L δ η κ P Q ζ : ℝ}
    (hC : Swaps.Connections s.axis none v ρ W B T K gap L δ η)
    (h1 : Separated none ρ W T K gap b a₀ (q.site b) (q.site a₀))
    (h2 : Separated none ρ W T K gap b a (q.site b) y)
    (hδ : 0 ≤ δ*ρ) (hw' : 0 ≤ δ*W) (ht : |time a₀ - time a| ≤ δ*ρ)
    (hy : |(q.site a₀:ℝ) - y| ≤ δ*W)
    (hP : (cost v (q.restrict q.first a₀)) - c' ≤ classCost s v J' - κ + P*B)
    (hPQ : (P+Q)*B ≤ ζ*B) : κ + (Q - (η+ζ))*B ≤ (cost v w) := by
  obtain ⟨r,hr,cr⟩ := connect_near hC h1 h2 (by simpa using hδ) ht (by simpa using hw') hy
    (cut_endpoints hc hq.1.1 q1 q2 hba)
  have e1 := cut_endpoints hc hq.1.1 (on_first hq.1.1) q1 q1.2.1
  obtain ⟨g1,c1⟩ := glue hc hr hw v
  obtain ⟨g2,c2⟩ := glue hc e1 g1 v
  have h4 := cut_cost hc hq.1.1 (on_first hq.1.1) q1 q2 q1.2.1 hba v
  have hs : q.site q.first = q.start :=
    congrArg History.start (hc.2.1 q none hq.1.1 b q1)
  obtain ⟨_,k,hk,rfl⟩ := runs_offer.mp hq
  have h5 := class_le (J := J') hA ⟨⟨g2.1.1,g2.1.2.1.trans hq.1.2.1,g2.1.2.2⟩,g2.2⟩
    ⟨k,by rw [hs]; exact hk,rfl⟩ v
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
