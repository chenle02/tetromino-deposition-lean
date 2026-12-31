/-
Le Chen. A1, Chapter 20. Square adaptation of
Shells/Variables/{PathCost,Slice,Replacement,Instant}. Every ordinary decision pays one.
-/
module

public import TetrominoDeposition.Sh.CutMass.FreeMotionTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.Variables.Instant

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Free

open Shells Shells.Variables
open Cell (AxisZ)
open Sh.SlabCost (cost)

variable {X : AxisZ} {p q : History} {a b c d : Layer}

lemma join_pay (v : ℝ) (h : p.last = q.first) :
    cost v (p.join q) = cost v p + cost v q := by
  unfold cost
  rw [Anchor.pay_join]
  simp only [History.duration, History.join, h]
  ring

lemma split_pay (hc : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a p.last) :=
  (congrArg (cost v) (hc.2.1 p none hp a ha)).symm.trans (join_pay v rfl)

lemma middle_pay (hc : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (hb : p.On none b) (hc' : p.On none c)
    (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    cost v (p.restrict a c) = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have hv := cut_valid hc hp ha hc' (hab.trans hbc)
  have h : (p.restrict a c).On none b := ⟨hb.1,hab,hbc⟩
  rw [split_pay hc hv h v]
  change cost v ((p.restrict a c).restrict a b) + cost v ((p.restrict a c).restrict b c) = _
  rw [cut_cut hc hp ha hc' le_rfl hab hbc,cut_cut hc hp ha hc' hab hbc le_rfl]

lemma three_pay (hc : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (hb : p.On none b) (hab : a ≤ b) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a b) +
      cost v (p.restrict b p.last) := by
  rw [split_pay hc hp hb v, middle_pay hc hp (on_first hp) ha hb ha.2.1 hab v]

lemma put_back {l g r : History} {i x y z : ℤ} (hc : Cutting X)
    (hl : Endpoints X none a b i x l) (hg : Endpoints X none b c x y g)
    (hr : Endpoints X none c d y z r) (v : ℝ) :
    ∃ q, Endpoints X none a d i z q ∧ cost v q = cost v l + cost v g + cost v r := by
  have hmid := join_endpoints hc hl hg
  exact ⟨_,join_endpoints hc hmid hr,
    (join_pay v (hmid.1.2.2.trans hr.1.2.1.symm)).trans
    (congrArg (· + cost v r) (join_pay v (hl.1.2.2.trans hg.1.2.1.symm)))⟩

/-- At coincident times the time charge vanishes. The step count is at most two. -/
lemma instant_pay (hp : p.Valid X none) (ht : time p.first = time p.last) (v : ℝ) :
    |(p.finish:ℝ)-p.start| ≤ 2 ∧ |cost v p| ≤ 2 := by
  refine ⟨(Variables.instant hp ht v).1,?_⟩
  rw [cost,History.duration,ht,sub_self,mul_zero,zero_sub,abs_neg,Anchor.pay,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast instant_length hp ht

/-- Free endpoint with a fixed starting site. -/
def Near (X : AxisZ) (a b : Layer) (v e : ℝ) (p : History) : Prop :=
  p.Across X none a b ∧ ∀ q : History, q.Across X none a b → q.start = p.start →
    cost v p ≤ cost v q + e

/-- Controlling every visit within every sufficiently long segment. -/
def Ranges (S : Scales) (s L : ℝ) (p : History) : Prop :=
  ∀ a b, p.On none a → p.On none b → a ≤ b →
    let h := time b - time a
    s ≤ h → ∀ c d, p.On none c → p.On none d → c ∈ Icc a b → d ∈ Icc a b →
      |(p.site c : ℝ) - p.site d| ≤ L*S.W h

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Free
