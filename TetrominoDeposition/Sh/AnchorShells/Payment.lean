/-
Le Chen. Square IV.2. The payment of a square history, including both option layers. Book,
Chapter 20. The slab and path predicates adapt
Shells.Variables.{Slab,Paths,RepresentativeSlab,Ordinary}. The comparison used in the descent
fixes the start of the given path.
-/
module

public import TetrominoDeposition.Shells.Variables.Assemble
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Sh.AnchorShells.View

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells

open Cell (AxisZ RecordZ)

/-- Each recorded launch pays one. The optional global shift has no tag. -/
def History.anchorReward (p : History) : ℕ :=
  (p.steps.filter fun d => d.tag.isSome).length

def History.anchorCost (p : History) (v : ℝ) : ℝ := v * p.duration - p.anchorReward

lemma History.anchorReward_eq {p : History} {X : AxisZ} (hp : p.Valid X none) :
    p.anchorReward = p.steps.length := by
  unfold anchorReward
  congr 1
  refine List.filter_eq_self.mpr fun d hd => ?_
  obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 d hd
  obtain ⟨_,_,_,_,_,ht⟩ := Exchange.required_ordinary.mp hr
  rw [ht]
  rfl

lemma History.anchorCost_eq {p : History} {X : AxisZ} (hp : p.Valid X none) (v : ℝ) :
    p.anchorCost v = Sh.Refill.cost v p := by
  rw [anchorCost,anchorReward_eq hp]
  rfl

end TetrominoDeposition.Shells

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ RecordZ)

/-- Ordinary paths only. Both layers at either face are tested, at
positive duration. The displacement in Φ is signed. -/
def Slab (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (I : Band) (u : ℝ) (X : AxisZ) : Prop :=
  ∀ a b, IsLayer none a → IsLayer none b →
    left I ≤ time a → time b ≤ right I → time a < time b →
    ∀ x y : ℤ,
      let h := time b - time a
      let z := (y : ℝ) - x
      let A := budget S I u h (min |(x : ℝ)| |(y : ℝ)|)
      (∀ p, Endpoints X none a b x y p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ p.anchorCost v) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none a b x y p ∧
        p.anchorCost v ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

/-- P:tt-cost, restricted to centre zero and a deterministic translate
of a single slab. Q is the law of one stored half. The event belongs to
the sigma algebra of the increments in that slab. There is no exchange
or simultaneous control over shells in this input. -/
def OneSlab (Q : Measure RecordZ) (S : Scales) (v : ℝ)
    (F : Shape) (ε : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
    ∀ I : Band, ∀ u : ℝ, 1 ≤ u →
      ∃ A : Set RecordZ, MeasurableSet A ∧
        Q.real {x | crop I x ∉ A} ≤ C * Real.exp (-u) ∧
        ∀ X : AxisZ, RegularAxis X → Clear I X →
          crop I (side I.1 X) ∈ A → Slab S v F ε C k I u X

/-- B₀ is chosen before the tolerance. The cone, the smaller support
threshold and the constants may depend on that tolerance. -/
def LineCosts (Q : Measure RecordZ) (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/4 →
    ∃ F : Shape, F.Valid S v B₀ ∧ OneSlab Q S (v 0) F ε

/-- The representative receives an ordinary slab estimate on the
whole line. Outside the tested window the two records may differ. -/
def Windows (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (m : ℕ)
    (I : Band) (V : ℝ) (X : AxisZ) : Prop :=
  RegularAxis X ∧ Clear I X ∧
    ∃ n : ℕ, (n:ℝ)+1 ≤ V ∧ ∀ k, ∃ Y, RegularAxis Y ∧ Clear I Y ∧
      Matches I (reach S I k) X Y ∧ Slab S v F ε C m I (precision n k) Y

/-- Only observations in the given box in time are tested. The
positions are absolute and the cost is that of the restricted history.
Zero duration does not exclude a change of layer. -/
def Controlled (p : History) (o : ZeroOption) (v T R C δ η : ℝ) : Prop :=
  (∀ a, p.On o a → nearTime T a → nearSite R (p.site a)) ∧
  ∀ a b, p.On o a → p.On o b → a ≤ b → nearTime T a → nearTime T b →
    |(p.restrict a b).anchorCost v| ≤ C ∧
    (time b - time a ≤ δ → |(p.site b : ℝ) - p.site a| ≤ η)

/-- Part 1. T,K,A are the time radius, site radius and cost allowance.
L is a common polynomial bound. δ,η are in rescaled units. -/
def BoundedPaths (X : AxisZ) (o : ZeroOption) (v r w b T K A L δ η : ℝ) : Prop :=
  ∀ p : History, p.Valid X o → nearTime (T*r) p.first → nearTime (T*r) p.last →
    (nearSite (K*w) p.start ∨ nearSite (K*w) p.finish) →
    -(L*b) ≤ p.anchorCost v ∧
    (p.duration ≤ δ*r → -(η*b) ≤ p.anchorCost v) ∧
    (p.anchorCost v ≤ A*b → Controlled p o v (T*r) (L*w) (L*b) (δ*r) (η*w))

def Offered (X : AxisZ) (o : ZeroOption) (v s : ℝ) (p : History) :=
  p.Valid X o ∧ ∀ q : History, q.Across X none (ordinary p.first) (ordinary p.last) →
    q.start = p.start → p.anchorCost v ≤ q.anchorCost v + s

/-- Near optimality here compares with all ordinary paths having the
same start and a free end. The offer cancels in that comparison. -/
def LongPaths (X : AxisZ) (o : ZeroOption) (v r w b T K L δ η R : ℝ) : Prop :=
  ∀ p : History, r ≤ p.duration → p.duration ≤ R →
    time p.first ≤ 0 → 0 ≤ time p.last → Offered X o v b p → nearSite R p.start →
      Visit p o (T*r) (K*w) → Controlled p o v (T*r) (L*w) (L*b) (δ*r) (η*w)

variable {X : AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma cost_join (v : ℝ) (h : p.last = q.first) :
    (p.join q).anchorCost v = p.anchorCost v + q.anchorCost v := by
  simp only [History.anchorCost,History.duration,History.anchorReward,History.join,
    List.filter_append,List.length_append,Nat.cast_add,h]
  ring

lemma cost_split (hc : Cutting X) (hp : p.Valid X o) (ha : p.On o a) (v : ℝ) :
    p.anchorCost v = (p.restrict p.first a).anchorCost v + (p.restrict a p.last).anchorCost v :=
  (congrArg (fun q : History => q.anchorCost v) (hc.2.1 p o hp a ha)).symm.trans (cost_join v rfl)

lemma cut_cost (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hc' : p.On o c)
    (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    (p.restrict a c).anchorCost v = (p.restrict a b).anchorCost v + (p.restrict b c).anchorCost v := by
  have hv := cut_valid hc hp ha hc' (hab.trans hbc)
  have h : (p.restrict a c).On o b := ⟨hb.1,hab,hbc⟩
  rw [cost_split hc hv h v]
  change ((p.restrict a c).restrict a b).anchorCost v + ((p.restrict a c).restrict b c).anchorCost v = _
  rw [cut_cut hc hp ha hc' le_rfl hab hbc,cut_cut hc hp ha hc' hab hbc le_rfl]

lemma empty_cut (p : History) (a : Layer) (v : ℝ) : (p.restrict a a).anchorCost v = 0 := by
  have h : p.steps.filter (fun z => decide (a < z.post ∧ z.post ≤ a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _
    simp only [decide_eq_true_eq]
    exact fun hz => hz.1.not_ge hz.2
  rw [History.restrict,h]
  simp [History.anchorCost,History.anchorReward,History.duration]

lemma instant (hp : p.Valid X o) (ht : time p.first = time p.last) (v : ℝ) :
    |(p.finish:ℝ) - p.start| ≤ 2 ∧ |p.anchorCost v| ≤ 2 := by
  refine ⟨(Variables.instant hp ht v).1,?_⟩
  have h : p.anchorReward ≤ 2 :=
    (List.length_filter_le _ _).trans (instant_length hp ht)
  rw [History.anchorCost,History.duration,ht,sub_self,mul_zero,zero_sub,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h

theorem stay (hx : RegularAxis X) (ha : IsLayer none a) (hb : IsLayer none b)
    (hab : a ≤ b) (i : ℤ) (v : ℝ) :
    ∃ p, Endpoints X none a b i i p ∧ p.anchorCost v ≤ v * (time b - time a) := by
  obtain ⟨p,hp,_⟩ := Variables.stay hx ha hb hab i v
  refine ⟨p,hp,?_⟩
  rw [History.anchorCost,History.duration,hp.1.2.1,hp.1.2.2]
  exact sub_le_self _ (Nat.cast_nonneg _)

end TetrominoDeposition.Shells.Variables.Square
