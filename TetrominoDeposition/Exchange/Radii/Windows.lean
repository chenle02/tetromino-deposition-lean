/-
Le Chen. The two uses of the window theorem at one radius: two exteriors around the same
interior, and one system before and after a change off the region. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Systems
public import TetrominoDeposition.Exchange.Radii.Arrays
import TetrominoDeposition.Exchange.OperationsViews

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Variables
open Cell (AxisZ Horizon Tag)
open Graphical (Counts)
open Match (hole assigned)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts} {B : Clock → Cell.Bits}
  {l : Bool → Ordered.Offers} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs}

lemma view_regular (hC : Translates C) (A : ℝ) (z : Pairs) (k : Bool) :
    RegularAxis (Variables.side k (view C A z)) := by
  cases k
  · exact (hC _ _ _ z.2.2.2).1
  · exact (hC _ _ _ z.2.1.2).1

/-- In the hole, the assignment (k,i) has the launches of the copy i. -/
lemma assigned_inside (hC : Translates C) (op : Operations C A G swap fill) {S : Scales}
    {r D : ℝ} {z : Pairs} (hz : z ∈ G) (k i : Bool) {t : ℝ} {p : Tag} (ht : |t| ≤ r)
    (hp : |(p.1 : ℝ)| ≤ D * S.W r) :
    Launch (assigned S r D (view C A z) k i) t p ↔
      Launch (Variables.side i (view C A z)) t p := by
  unfold assigned
  split_ifs with h
  · rw [h]
  have hb : |t| ≤ (hole S r D 1 p : ℝ) := by
    simp only [hole, ite_eq_left hp, one_mul]
    rwa [Real.coe_toNNReal _ ((abs_nonneg t).trans ht)]
  have h1 := view_regular hC A (swap (hole S r D 1) z) k
  rw [(op.swap_good _ z hz).2] at h1
  have g1 := view_regular hC A z true
  have g2 := view_regular hC A z false
  cases k <;> cases i
  · exact absurd rfl h
  · exact (Ops.refill_launch g2 g1 h1 t p).trans (by rw [ite_eq_left hb])
  · exact (Ops.refill_launch g1 g2 h1 t p).trans (by rw [ite_eq_left hb])
  · exact absurd rfl h

/-- The system of the assignment: the exterior of the copy k, the interior of the copy i. -/
def placed (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (swap : Horizon → Pairs → Pairs) (c : Horizon) (z : Pairs)
    (k i : Bool) : System := systemAt C A N B l (arrange swap c z k i) k

/-- The window test of the assignment, at a clock of the good set. -/
def Passes (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (N : Clock → Counts) (B : Clock → Cell.Bits)
    (l : Bool → Ordered.Offers) (swap : Horizon → Pairs → Pairs) (c : Horizon)
    (good : Set Clock) (V : WindowPair) (L : ℝ) (z : Pairs) (k i : Bool) : Prop :=
  clockAt (arrange swap c z k i) k ∈ good ∧ Works V L (placed C A N B l swap c z k i)

lemma placed_self {c : Horizon} (z : Pairs) (i : Bool) :
    placed C A N B l swap c z i i = systemAt C A N B l z i := by simp [placed, arrange]

/-- Two exteriors around one interior have the same launches between the windows. -/
lemma placed_region (hC : Translates C) (op : Operations C A G swap fill) {S : Scales}
    {r D h w : ℝ} (hr : 0 ≤ r) (hh : h ≤ 1) (hD : 0 ≤ D * S.W r) {z : Pairs} (hz : z ∈ G)
    (k k' i : Bool) : SameRegion (Match.windows S r D h w)
      (placed C A N B l swap (hole S r D 1) z k i)
      (placed C A N B l swap (hole S r D 1) z k' i) := by
  intro t x e h1 h2 h3
  have h4 : h * r ≤ r := mul_le_of_le_one_left hr hh
  have ht : |t| ≤ r := abs_le.2 ⟨by change -(h*r) ≤ t at h1; linarith,
    by change t < h*r at h2; linarith⟩
  have hx : |(x : ℝ)| ≤ D * S.W r := by
    change |(x : ℝ)| < D/2 * S.W r at h3
    linarith
  unfold placed
  rw [arrange_axis op hz, arrange_axis op hz, assigned_inside hC op hz _ _ ht hx,
    assigned_inside hC op hz _ _ ht hx]

section Weights

variable {μ : Measure Clock} {α ζ g b₀ : ℝ} {W : ℕ → ℝ} {good : Set Clock}
  {bad : ℕ → Ordered.Offers → Set (Cut × Clock)} {n : ℕ} {V : WindowPair}

/-- The weights of the pair at the size n, for the two lists. -/
def weights (N : Clock → Counts) (B : Clock → Cell.Bits) (μ : Measure Clock) (α ζ g b₀ : ℝ)
    (W : ℕ → ℝ) (good : Set Clock) (bad : ℕ → Ordered.Offers → Set (Cut × Clock)) (n : ℕ)
    (l : Bool → Ordered.Offers) : Ordered.Weights Pairs :=
  let F := priceFamily N B α W ζ g good
  Ordered.paired (F.experiment μ b₀ bad n (l false)) (F.experiment μ b₀ bad n (l true))

/-- `Patch.Windows.pair`, at every point of G. -/
theorem pair_weights (hC : Translates C) {S : Scales} {r D h w : ℝ}
    (op : Operations C ((priceFamily N B α W ζ g good).N n) G swap fill)
    (hL : 0 < Real.log (2+n) ^ b₀) (hr : 0 < r) (h0 : 0 < h) (hh : h ≤ 1)
    (hD : 0 ≤ D * S.W r) {z : Pairs} (hz : z ∈ G) (i : Bool) :
    let A := (priceFamily N B α W ζ g good).N n
    let P := Passes C A N B l swap (hole S r D 1) good (Match.windows S r D h w)
      (Real.log (2+n) ^ b₀) z
    let y := fun k => signatureOf (Match.windows S r D h w) (placed C A N B l swap (hole S r D 1) z k i)
    let v := value swap (weights N B μ α ζ g b₀ W good bad n l) (hole S r D 1) z
    P false i → P true i → y false = y true → v false i = v true i := by
  intro A P y v h1 h2 h3
  obtain ⟨e1, e2⟩ := weights_eq hL (mul_pos h0 hr) (mul_pos h0 hr) h1.2 h2.2
    (placed_region hC op hr.le hh hD hz false true i) h3
  simp only [v, value_arrange]
  exact (paired_system h1.1).trans ((Prod.ext e1 e2).trans (paired_system h2.1).symm)

/-- `Patch.Windows.change`, at every two points. -/
theorem change_weights {L : ℝ} (hL : 0 < Real.log (2+n) ^ b₀) (hu : 0 < V.u) (hw : 0 < V.w)
    {c : Horizon} {x y : Pairs} {i : Bool} (hLe : L = Real.log (2+n) ^ b₀) :
    let A := (priceFamily N B α W ζ g good).N n
    let P := fun z => Passes C A N B l swap c good V L z i i
    let s := fun z => placed C A N B l swap c z i i
    P x → P y → SameRegion V (s x) (s y) → signatureOf V (s x) = signatureOf V (s y) →
      weights N B μ α ζ g b₀ W good bad n l x i = weights N B μ α ζ g b₀ W good bad n l y i := by
  intro A P s h1 h2 h3 h4
  subst hLe
  obtain ⟨e1, e2⟩ := weights_eq hL hu hw h1.2 h2.2 h3 h4
  have g1 : clockAt x i ∈ good := by simpa [arrange] using h1.1
  have g2 : clockAt y i ∈ good := by simpa [arrange] using h2.1
  simp only [placed_self] at e1 e2
  exact (paired_system g1).trans ((Prod.ext e1 e2).trans (paired_system g2).symm)

end Weights

end TetrominoDeposition.Exchange.Radii
