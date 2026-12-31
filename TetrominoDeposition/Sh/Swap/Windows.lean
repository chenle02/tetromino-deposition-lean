/- Le Chen. J1–J3. The six choices, both classes and both portions of each path. -/
module

public import TetrominoDeposition.Sh.Swap.Tracks

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

open Radii
namespace Record

variable {E : Type*} [MeasurableSpace E] {s : E → Vacancy.Trial}

def left (z : Vacancy.Trial) (i : Text) :=
  written none (pre z.T) (Vacancy.face z.T z.o.1.toNNReal) i (axis z.n)
def right (z : Vacancy.Trial) (i : Text) :=
  written none (Vacancy.face z.T z.o.1.toNNReal) (post 0) i (axis z.n)

def room (z : Vacancy.Trial) (p : History) (a b d : Layer) (K W : Set ℤ) : Prop :=
  Correct none p (axis z.n) → p.site (z.place d) - z.o.2 ∈ W ∧ track z p a b K

def check (V : Vacancy.Windows) (K : Set ℤ) (L : ℝ) (z : Vacancy.Trial)
    (o : ZeroOption) (J : Bool) (A : Sources) : Prop :=
  ∀ (k : Fin A.size) (i l : Text) (m f y : ℤ) (j : Option ℤ) (b : Bool),
    let p := left z i
    let q := right z l
    let hit := j = some (f-y)
    Correct none p (axis z.n) → Correct none q (axis z.n) → p.finish = f → z.o.2 = y →
    o = some (j,b) ∧ i.1 = A.site k ∧ (if hit then |m-f| ≤ 1 else m = f) ∧
      l.1 = (if b then m-1 else m) →
    z.best J - 5*L ≤ A.offer k + i.2.length + (if hit then 1 else 0) + l.2.length →
    room z p V.lo (after 0) V.lo K V.first ∧ m-y ∈ K ∧ room z q (after 0) V.hi V.hi K V.second

lemma check_iff {z : Vacancy.Trial} (hr : regular z.n) {V : Vacancy.Windows} {K : Set ℤ}
    (hk : V.region = {q | q.2 ∈ K}) (L : ℝ) (o : ZeroOption) (J : Bool) :
    check V K L z o J (z.cls J) ↔
      ∀ p m q v, z.Runs o J p m q v → z.best J - 5*L ≤ v →
      p.site (z.place V.lo) - z.o.2 ∈ V.first ∧
      q.site (z.place V.hi) - z.o.2 ∈ V.second ∧
      (∀ c, IsLayer none c → V.lo ≤ c → c ≤ after 0 →
        (time c,p.site (z.place c) - z.o.2) ∈ V.region) ∧
      (0,m-z.o.2) ∈ V.region ∧
      (∀ c, IsLayer none c → after 0 ≤ c → c ≤ V.hi →
        (time c,q.site (z.place c) - z.o.2) ∈ V.region) := by
  rw [hk]
  have hi (i : Text) : pay (left z i) = i.2.length := by simp [pay,left,written]
  have hl (l : Text) : pay (right z l) = l.2.length := by simp [pay,right,written]
  constructor
  · rintro h p m q v ⟨hp,hq,_,j,b,ho,⟨k,hk,rfl⟩,hm,hs,rfl⟩ hv
    obtain ⟨i,hi',rfl⟩ := (across_iff (axis_regular hr)).mp hp
    obtain ⟨l,hl',rfl⟩ := (across_iff (axis_regular hr)).mp hq
    obtain ⟨u,hy,w⟩ := h k i l m _ z.o.2 j b hi' hl' rfl rfl ⟨ho,hk,hm,hs⟩
      (by rw [← hi i,← hl l]; exact hv)
    exact ⟨(u hi').1,(w hl').1,(u hi').2,hy,(w hl').2⟩
  · intro h k i l m f y j b
    dsimp only
    rintro hp hq rfl rfl ⟨ho,hk,hm,hs⟩ hv
    rw [← hi i,← hl l] at hv
    have run : z.Runs o J (left z i) m (right z l)
        ((z.cls J).offer k + pay (left z i) +
          (if j = some ((left z i).finish - z.o.2) then 1 else 0) + pay (right z l)) :=
      ⟨(across_iff (axis_regular hr)).mpr ⟨i,hp,rfl⟩,
       (across_iff (axis_regular hr)).mpr ⟨l,hq,rfl⟩,_,j,b,ho,⟨k,hk,rfl⟩,hm,hs,rfl⟩
    obtain ⟨a,d,e,g,t⟩ := h _ _ _ _ run hv
    exact ⟨fun _ => ⟨a,e⟩,g,fun _ => ⟨d,t⟩⟩

variable (h : Record s)
include h

lemma check_meas (V : Vacancy.Windows) (K : Set ℤ) (L : ℝ) (o : ZeroOption) (J : Bool)
    (A : Sources) (ha : IsLayer none V.lo) (hab : V.lo ≤ after 0) (hb : after 0 ≤ V.hi) :
    MeasurableSet {x | check V K L (s x) o J A} := by
  refine test_forall fun k => test_forall fun i => test_forall fun l => test_forall fun m =>
    test_forall fun f => test_forall fun y => test_forall fun j => test_forall fun b => ?_
  have hf : Measurable fun x => (left (s x) i).finish :=
    site_test (a := fun x => pre (s x).T)
      (b := fun x => Vacancy.face (s x).T (s x).o.1.toNNReal) h.measX none i h.face
  exact test_imp (correct_test h.measX h.startT h.face none i)
    (test_imp (correct_test h.measX h.face (Laid.const _) none l)
    (test_imp (measurableSet_eq_fun hf measurable_const)
    (test_imp (measurableSet_eq_fun h.cut.snd measurable_const)
    (test_imp (test_const _) (test_imp (measurableSet_le ((h.best J).sub_const _) measurable_const)
    ((h.tested h.startT h.face i ha hab K V.first (d := V.lo)).inter
      ((test_const _).inter (h.tested h.face (Laid.const (post 0)) l
        (.inr (.inl rfl)) hb K V.second (d := V.hi)))))))))

lemma catches {V : Vacancy.Windows} {K : Set ℤ}
    (hk : V.region = {q | q.2 ∈ K}) (L : ℝ) (ha : IsLayer none V.lo)
    (hab : V.lo ≤ after 0) (hb : after 0 ≤ V.hi) :
    MeasurableSet {x | V.Catches (s x) L} := by
  refine test_forall fun o => test_imp (test_const _) (test_forall fun J => ?_)
  obtain ⟨A,hA⟩ := h.source J
  have e (x : E) := check_iff (h.reg x) hk L o J
  simp only [← e,hA]
  exact h.check_meas V K L o J A ha hab hb

lemma works (t : Trial) (j : ℕ) (hg : t.B.Geometry) :
    MeasurableSet {x | t.Works j (s x)} := by
  have hp : 0 < t.B.h * Variables.radius j := mul_pos hg.2.2.1.1 (by unfold Variables.radius; positivity)
  exact h.valid.inter (h.quiet.inter ((h.fits _).inter (h.catches
    (K := {i | |(i:ℝ)| < t.B.D / 2 * t.B.S.W (Variables.radius j)}) rfl _ (.inl rfl)
    (Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_zero.mpr hp)))
    (Prod.Lex.toLex_le_toLex.mpr (.inl hp)))))

end Record

end TetrominoDeposition.Sh.Swap
