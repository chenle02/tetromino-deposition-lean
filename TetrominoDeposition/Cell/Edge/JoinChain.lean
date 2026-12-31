/-
Le Chen. The edge chord, module 7 (joining), part 1: chains of windows built backwards from
the output, each window rolled to the site that the later windows reach, and the law of such a
rolled window. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.TwoChoices
public import TetrominoDeposition.Cell.FilmOffsets

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### Film identities -/

section Film

lemma early_val1 (L : Time) (f : Film) (i : ℤ) (t : Time) :
    (early L f).val.1 i t = f.val.1 i (min t L) := rfl

lemma early_val2 (L : Time) (f : Film) (q : ℤ × ℕ) :
    (early L f).val.2 q = if q.2 < f.val.1 q.1 L then f.val.2 q else (19, false) := rfl

lemma excerpt_val1 (a s : Time) (f : Film) (i : ℤ) (u : Time) :
    (excerpt a s f).val.1 i u = f.val.1 i (a + min u s) - f.val.1 i a := rfl

lemma excerpt_val2 (a s : Time) (f : Film) (q : ℤ × ℕ) :
    (excerpt a s f).val.2 q = if q.2 < f.val.1 q.1 (a + s) - f.val.1 q.1 a then
      f.val.2 (q.1, f.val.1 q.1 a + q.2) else (19, false) := rfl

/-- An excerpt inside [0, L] reads only the film up to time L. -/
lemma excerpt_early {a s L : Time} (h : a + s ≤ L) (f : Film) :
    excerpt a s (early L f) = excerpt a s f := by
  have ha : a ≤ L := le_trans le_self_add h
  apply Subtype.ext
  apply Prod.ext
  · funext i u
    have h1 : a + min u s ≤ L := le_trans (add_le_add le_rfl (min_le_right u s)) h
    change (excerpt a s (early L f)).val.1 i u = (excerpt a s f).val.1 i u
    rw [excerpt_val1, excerpt_val1, early_val1, early_val1, min_eq_left h1, min_eq_left ha]
  · funext p
    have hm : f.val.1 p.1 (a + s) ≤ f.val.1 p.1 L := (f.property.1 p.1).2.1 h
    have hm2 : f.val.1 p.1 a ≤ f.val.1 p.1 (a + s) := (f.property.1 p.1).2.1 le_self_add
    change (excerpt a s (early L f)).val.2 p = (excerpt a s f).val.2 p
    rw [excerpt_val2, excerpt_val2, early_val2, early_val1, early_val1, min_eq_left h,
      min_eq_left ha]
    by_cases h1 : p.2 < f.val.1 p.1 (a + s) - f.val.1 p.1 a
    · have h2 : f.val.1 p.1 a + p.2 < f.val.1 p.1 L := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]

lemma roll_late (t : Time) (k : ℤ) (f : Film) : roll k (late t f) = late t (roll k f) := by
  apply Subtype.ext
  rfl

lemma excerpt_roll (a s : Time) (k : ℤ) (f : Film) :
    excerpt a s (roll k f) = roll k (excerpt a s f) := by
  rw [excerpt, excerpt, ← roll_late, roll_early]

lemma excerpt_late (a b s : Time) (f : Film) : excerpt b s (late a f) = excerpt (a + b) s f := by
  rw [excerpt, excerpt, late_add]

/-- A function read off through a countable-valued index is measurable. -/
lemma meas_dep {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {K : X → ℤ}
    (hK : Measurable K) {F : ℤ → X → Y} (hF : ∀ k, Measurable (F k)) :
    Measurable fun x => F (K x) x := by
  intro s hs
  have e : (fun x => F (K x) x) ⁻¹' s = ⋃ k : ℤ, K ⁻¹' {k} ∩ F k ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨K x, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => (hK (measurableSet_singleton k)).inter (hF k hs)

lemma meas_dep_set {X : Type*} [MeasurableSpace X] {K : X → ℤ} (hK : Measurable K)
    {S : ℤ → Set X} (hS : ∀ k, MeasurableSet (S k)) : MeasurableSet {x | x ∈ S (K x)} := by
  have e : {x | x ∈ S (K x)} = ⋃ k : ℤ, K ⁻¹' {k} ∩ S k := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨K x, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => (hK (measurableSet_singleton k)).inter (hS k)

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The window over [0, L], rolled by an integer read from the film after L, is a fresh
copy of the window, independent of that later film (fresh clocks and translation). -/
theorem skew_mp (hc : MarkedClocks α ρ frames flags) (L : Time) {K : Film → ℤ}
    (hK : Measurable K) :
    MeasurePreserving (fun g => (late L g, roll (K (late L g)) (early L g)))
      ρ (ρ.prod (pastLaw ρ L)) := by
  have h1 := (Measure.measurePreserving_swap (μ := pastLaw ρ L) (ν := ρ)).comp (split_film hc L)
  have h2 : MeasurePreserving (fun p : Film × Film => (p.1, roll (K p.1) p.2))
      (ρ.prod (pastLaw ρ L)) (ρ.prod (pastLaw ρ L)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id ρ)
      (meas_dep (hK.comp measurable_fst) fun k => (roll_meas k).comp measurable_snd)
      (Filter.Eventually.of_forall fun G => (roll_past hc L (K G)).map_eq)
  exact h2.comp h1

end Film

/-! ### Blocks of windows -/

/-- One level: window length, the two choices (`true` right, `false` left) of a start site
for a path into the output 0 of a window film, and their exact weights. -/
structure Kit where
  l : Time
  ch : Bool → Film → ℤ
  wt : Bool → Film → ℤ

namespace Kit

variable (k : Kit) (v0 : ℝ)

/-- The positive shortfall of a choice from l v0. -/
def sf (b : Bool) (w : Film) : ℝ := max ((k.l : ℝ) * v0 - k.wt b w) 0

/-- The window films on which the choice is an exact path weight. -/
def goodSet (b : Bool) : Set Film :=
  {w | probe (initialWindow k.l) (k.ch b w) 0 (k.wt b w) (tape w)}

lemma sf_nonneg (b : Bool) (w : Film) : 0 ≤ k.sf v0 b w := le_max_right _ _

/-- A block of n windows over [a, a + n l], built backwards from the output site y:
the displacement of its start from y and the sum of the shortfalls. The window at a is
rolled so that the site reached by the later windows becomes 0. -/
def blk (typ : ℕ → Bool) : ℕ → Time → ℤ → Film → ℤ × ℝ
  | 0, _, _, _ => (0, 0)
  | n + 1, a, y, f =>
    let p := blk typ n (a + k.l) y f
    let w := roll (-(y + p.1)) (excerpt a k.l f)
    (p.1 + k.ch (typ n) w, p.2 + k.sf v0 (typ n) w)

/-- Every window of the block is good. -/
def blkGood (typ : ℕ → Bool) : ℕ → Time → ℤ → Film → Prop
  | 0, _, _, _ => True
  | n + 1, a, y, f =>
    blkGood typ n (a + k.l) y f ∧
      roll (-(y + (k.blk v0 typ n (a + k.l) y f).1)) (excerpt a k.l f) ∈ k.goodSet (typ n)

end Kit

/-! ### Chains of levels -/

/-- The levels of the joining argument: kits, numbers of windows, the count of right
choices as a function of the remaining displacement, the input site and v0. -/
structure Plan where
  kit : ℕ → Kit
  nn : ℕ → ℕ
  cnt : ℕ → ℤ → ℕ
  x : ℤ
  v0 : ℝ

namespace Plan

variable (P : Plan)

/-- The duration of level i. -/
def dur (i : ℕ) : Time := P.nn i • (P.kit i).l

/-- The total duration of levels 0, …, k − 1. -/
def tot (k : ℕ) : Time := ∑ i ∈ Finset.range k, P.dur i

/-- The types inside level i: the first `cnt` windows (counted from the output) go right. -/
def typ (i : ℕ) (d : ℤ) : ℕ → Bool := fun j => decide (j < P.cnt i d)

/-- The chain of levels 0, …, k − 1 over [a, a + tot k], level 0 last in time, built
backwards from the output 0: the start site and the sum of shortfalls. -/
def pc : ℕ → Time → Film → ℤ × ℝ
  | 0, _, _ => (0, 0)
  | k + 1, a, f =>
    let p := pc k (a + P.dur k) f
    let q := (P.kit k).blk P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 f
    (p.1 + q.1, p.2 + q.2)

def pcGood : ℕ → Time → Film → Prop
  | 0, _, _ => True
  | k + 1, a, f =>
    pcGood k (a + P.dur k) f ∧
      (P.kit k).blkGood P.v0 (P.typ k (P.x - (P.pc k (a + P.dur k) f).1)) (P.nn k) a
        (P.pc k (a + P.dur k) f).1 f

lemma tot_succ (k : ℕ) : P.tot (k + 1) = P.dur k + P.tot k := by
  rw [tot, Finset.sum_range_succ, add_comm]; rfl

end Plan

/-! ### Pathwise: the chain is a path -/

section Path

variable {f : Film}

lemma window_path (hf : readyFilm f) {k : Kit} {b : Bool} {a : Time} {z : ℤ}
    (hw : roll (-z) (excerpt a k.l f) ∈ k.goodSet b) :
    ((k.wt b (roll (-z) (excerpt a k.l f)) : ℤ) : WithBot ℤ) ≤
      passage (frames f) f.val.2 a (a + k.l) (z + k.ch b (roll (-z) (excerpt a k.l f))) z := by
  set w := roll (-z) (excerpt a k.l f)
  have h1 : probe (initialWindow k.l) (k.ch b w) 0 (k.wt b w) (tape w) := hw
  have h2 := (shift_probe hf a k.l (-z) (z + k.ch b w) z (k.wt b w)).mp (by
    have e1 : z + k.ch b w + -z = k.ch b w := by ring
    have e2 : z + -z = 0 := by ring
    rw [e1, e2]; exact h1)
  exact (probe_excerpt hf a k.l _ _ _).mp h2

theorem blk_path (hf : readyFilm f) (k : Kit) (v0 : ℝ) (typ : ℕ → Bool) (n : ℕ) :
    ∀ (a : Time) (y : ℤ), k.blkGood v0 typ n a y f →
      ∃ q : ℤ, (q : WithBot ℤ) ≤
          passage (frames f) f.val.2 a (a + n • k.l) (y + (k.blk v0 typ n a y f).1) y ∧
        (n : ℝ) * k.l * v0 - (k.blk v0 typ n a y f).2 ≤ q := by
  induction n with
  | zero =>
    intro a y _
    refine ⟨0, ?_, by simp [Kit.blk]⟩
    simpa [Kit.blk] using passage_stay (b := f.val.2) (y := y) hf.1 (le_refl a)
  | succ n ih =>
    intro a y hg
    obtain ⟨hg1, hg2⟩ := hg
    obtain ⟨q, hq, hqv⟩ := ih (a + k.l) y hg1
    set p := k.blk v0 typ n (a + k.l) y f with hp
    set w := roll (-(y + p.1)) (excerpt a k.l f) with hw
    have hwin := window_path hf hg2
    refine ⟨k.wt (typ n) w + q, ?_, ?_⟩
    · have hj := join_bound (b := f.val.2) (x := y + p.1 + k.ch (typ n) w) (z := y + p.1)
        (y := y) hf.1 (le_self_add : a ≤ a + k.l)
        (show a + k.l ≤ a + (n + 1) • k.l by rw [succ_nsmul', ← add_assoc]; exact le_self_add)
      have ht : a + k.l + n • k.l = a + (n + 1) • k.l := by rw [succ_nsmul', add_assoc]
      rw [ht] at hq
      have hb : (k.blk v0 typ (n + 1) a y f).1 = p.1 + k.ch (typ n) w := rfl
      rw [hb, ← add_assoc, WithBot.coe_add]
      exact le_trans (add_le_add hwin hq) hj
    · have hb : (k.blk v0 typ (n + 1) a y f).2 = p.2 + k.sf v0 (typ n) w := rfl
      rw [hb]
      have hs : (k.l : ℝ) * v0 - k.wt (typ n) w ≤ k.sf v0 (typ n) w := le_max_left _ _
      push_cast
      linarith

theorem pc_path (hf : readyFilm f) (P : Plan) (k : ℕ) :
    ∀ a : Time, P.pcGood k a f →
      ∃ q : ℤ, (q : WithBot ℤ) ≤ passage (frames f) f.val.2 a (a + P.tot k) (P.pc k a f).1 0 ∧
        (P.tot k : ℝ) * P.v0 - (P.pc k a f).2 ≤ q := by
  induction k with
  | zero =>
    intro a _
    refine ⟨0, ?_, by simp [Plan.pc, Plan.tot]⟩
    simpa [Plan.pc, Plan.tot] using passage_stay (b := f.val.2) (y := 0) hf.1 (le_refl a)
  | succ k ih =>
    intro a hg
    obtain ⟨hg1, hg2⟩ := hg
    obtain ⟨q, hq, hqv⟩ := ih (a + P.dur k) hg1
    set p := P.pc k (a + P.dur k) f with hp
    obtain ⟨q', hq', hqv'⟩ := blk_path hf (P.kit k) P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 hg2
    refine ⟨q' + q, ?_, ?_⟩
    · have hj := join_bound (b := f.val.2)
        (x := p.1 + ((P.kit k).blk P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 f).1)
        (z := p.1) (y := 0) hf.1 (le_self_add : a ≤ a + P.dur k)
        (show a + P.dur k ≤ a + P.tot (k + 1) by rw [P.tot_succ, ← add_assoc]; exact le_self_add)
      have ht : a + P.dur k + P.tot k = a + P.tot (k + 1) := by rw [P.tot_succ, add_assoc]
      rw [ht] at hq
      rw [WithBot.coe_add]
      exact le_trans (add_le_add hq' hq) hj
    · have h1 : (P.pc (k + 1) a f).2 =
          p.2 + ((P.kit k).blk P.v0 (P.typ k (P.x - p.1)) (P.nn k) a p.1 f).2 := rfl
      have h2 : ((P.tot (k + 1) : Time) : ℝ) = (P.nn k : ℝ) * (P.kit k).l + P.tot k := by
        rw [P.tot_succ, NNReal.coe_add, Plan.dur, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      rw [h1, h2]
      push_cast
      nlinarith

end Path

/-! ### Shifts in time and space, truncation -/

section Shifts

variable (k : Kit) (v0 : ℝ) (typ : ℕ → Bool)

lemma blk_late (n : ℕ) : ∀ (a b : Time) (y : ℤ) (f : Film),
    k.blk v0 typ n b y (late a f) = k.blk v0 typ n (a + b) y f := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a b y f
    simp only [Kit.blk, ih a (b + k.l), excerpt_late, add_assoc]

lemma blkGood_late (n : ℕ) : ∀ (a b : Time) (y : ℤ) (f : Film),
    k.blkGood v0 typ n b y (late a f) ↔ k.blkGood v0 typ n (a + b) y f := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a b y f
    simp only [Kit.blkGood, ih a (b + k.l), blk_late, excerpt_late, add_assoc]

lemma blk_roll (n : ℕ) : ∀ (a : Time) (y : ℤ) (f : Film),
    k.blk v0 typ n a y f = k.blk v0 typ n a 0 (roll (-y) f) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a y f
    simp only [Kit.blk]
    rw [← ih (a + k.l) y f, excerpt_roll, roll_sum]
    have e : -(0 + (k.blk v0 typ n (a + k.l) y f).1) + -y =
        -(y + (k.blk v0 typ n (a + k.l) y f).1) := by ring
    rw [e]

lemma blkGood_roll (n : ℕ) : ∀ (a : Time) (y : ℤ) (f : Film),
    k.blkGood v0 typ n a y f ↔ k.blkGood v0 typ n a 0 (roll (-y) f) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a y f
    simp only [Kit.blkGood]
    rw [← ih (a + k.l) y f, ← blk_roll, excerpt_roll, roll_sum]
    have e : -(0 + (k.blk v0 typ n (a + k.l) y f).1) + -y =
        -(y + (k.blk v0 typ n (a + k.l) y f).1) := by ring
    rw [e]

lemma blk_early (n : ℕ) : ∀ (a L : Time) (y : ℤ) (f : Film), a + n • k.l ≤ L →
    k.blk v0 typ n a y (early L f) = k.blk v0 typ n a y f := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a L y f h
    have h1 : a + k.l + n • k.l ≤ L := by rwa [add_assoc, ← succ_nsmul']
    have h2 : a + k.l ≤ L := le_trans le_self_add h1
    simp only [Kit.blk, ih (a + k.l) L y f h1, excerpt_early h2]

lemma blkGood_early (n : ℕ) : ∀ (a L : Time) (y : ℤ) (f : Film), a + n • k.l ≤ L →
    (k.blkGood v0 typ n a y (early L f) ↔ k.blkGood v0 typ n a y f) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a L y f h
    have h1 : a + k.l + n • k.l ≤ L := by rwa [add_assoc, ← succ_nsmul']
    have h2 : a + k.l ≤ L := le_trans le_self_add h1
    simp only [Kit.blkGood, ih (a + k.l) L y f h1, blk_early k v0 typ n (a + k.l) L y f h1,
      excerpt_early h2]

lemma pc_late (P : Plan) (m : ℕ) : ∀ (a b : Time) (f : Film),
    P.pc m b (late a f) = P.pc m (a + b) f := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro a b f
    simp only [Plan.pc, ih a (b + P.dur m), blk_late, add_assoc]

lemma pcGood_late (P : Plan) (m : ℕ) : ∀ (a b : Time) (f : Film),
    P.pcGood m b (late a f) ↔ P.pcGood m (a + b) f := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro a b f
    simp only [Plan.pcGood, ih a (b + P.dur m), pc_late, blkGood_late, add_assoc]

end Shifts

/-! ### Measurability -/

section Meas

variable (k : Kit) (v0 : ℝ) (typ : ℕ → Bool)

lemma kit_goodSet_meas (hch : ∀ b, Measurable (k.ch b)) (hwt : ∀ b, Measurable (k.wt b)) (b : Bool) :
    MeasurableSet (k.goodSet b) := by
  have e : k.goodSet b = ⋃ x : ℤ, ⋃ q : ℤ,
      (k.ch b ⁻¹' {x} ∩ k.wt b ⁻¹' {q}) ∩ {g : Film | probe (initialWindow k.l) x 0 q (tape g)} := by
    ext w
    simp only [Kit.goodSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨x, q, ⟨hx, hq⟩, h⟩ => hx ▸ hq ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun q =>
    ((hch b (measurableSet_singleton x)).inter (hwt b (measurableSet_singleton q))).inter
      (probe_film_meas _ _ _ _)

lemma sf_meas (hwt : ∀ b, Measurable (k.wt b)) (b : Bool) : Measurable (k.sf v0 b) :=
  (measurable_const.sub ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (hwt b))).max
    measurable_const

variable (hch : ∀ b, Measurable (k.ch b)) (hwt : ∀ b, Measurable (k.wt b))
include hch hwt

lemma blk_meas (n : ℕ) : ∀ (a : Time) (y : ℤ),
    Measurable (fun f => (k.blk v0 typ n a y f).1) ∧ Measurable (fun f => (k.blk v0 typ n a y f).2) ∧
      MeasurableSet {f | k.blkGood v0 typ n a y f} := by
  induction n with
  | zero => intros; simp [Kit.blk, Kit.blkGood]
  | succ n ih =>
    intro a y
    obtain ⟨h1, h2, h3⟩ := ih (a + k.l) y
    have hw : Measurable fun f => roll (-(y + (k.blk v0 typ n (a + k.l) y f).1)) (excerpt a k.l f) :=
      meas_dep (K := fun f => -(y + (k.blk v0 typ n (a + k.l) y f).1))
        ((measurable_of_countable (fun z : ℤ => -(y + z))).comp h1)
        (F := fun z f => roll z (excerpt a k.l f)) fun z => (roll_meas z).comp (excerpt_meas _ _)
    refine ⟨?_, ?_, ?_⟩
    · exact h1.add ((hch _).comp hw)
    · exact h2.add ((sf_meas k v0 hwt _).comp hw)
    · exact h3.inter (hw (kit_goodSet_meas k hch hwt _))

end Meas

section PlanMeas

variable (P : Plan) (hch : ∀ i b, Measurable ((P.kit i).ch b))
  (hwt : ∀ i b, Measurable ((P.kit i).wt b))
include hch hwt

lemma pc_meas (m : ℕ) : ∀ a : Time,
    Measurable (fun f => (P.pc m a f).1) ∧ Measurable (fun f => (P.pc m a f).2) ∧
      MeasurableSet {f | P.pcGood m a f} := by
  induction m with
  | zero => intros; simp [Plan.pc, Plan.pcGood]
  | succ m ih =>
    intro a
    obtain ⟨h1, h2, h3⟩ := ih (a + P.dur m)
    set K := fun f => (P.pc m (a + P.dur m) f).1
    have hb := fun z : ℤ => blk_meas (P.kit m) P.v0 (P.typ m (P.x - z)) (hch m) (hwt m) (P.nn m) a z
    refine ⟨?_, ?_, ?_⟩
    · exact h1.add (meas_dep (K := K) h1
        (F := fun z f => ((P.kit m).blk P.v0 (P.typ m (P.x - z)) (P.nn m) a z f).1)
        fun z => (hb z).1)
    · exact h2.add (meas_dep (K := K) h1
        (F := fun z f => ((P.kit m).blk P.v0 (P.typ m (P.x - z)) (P.nn m) a z f).2)
        fun z => (hb z).2.1)
    · exact h3.inter (meas_dep_set (K := K) h1
        (S := fun z => {f | (P.kit m).blkGood P.v0 (P.typ m (P.x - z)) (P.nn m) a z f})
        fun z => (hb z).2.2)

end PlanMeas

end TetrominoDeposition.Cell.Edge
