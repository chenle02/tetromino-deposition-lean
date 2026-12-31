/- Le Chen. J1–J3. Checking every site between the two window faces. -/
module

public import TetrominoDeposition.Sh.Swap.Arrays
public import TetrominoDeposition.Exchange.PriceTable.MeetingReg

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

open Radii Vacancy.SquareWindows
variable {E : Type*} [MeasurableSpace E]

namespace Record

variable {s : E → Vacancy.Trial} (h : Record s)
include h

lemma valid : MeasurableSet {x | (s x).Valid} := by
  obtain ⟨M,hM⟩ := h.law
  obtain ⟨_,A,B,hs⟩ := h.data
  have hg : MeasurableSet {x | good (s x).n} := by
    simp only [h.eq]
    exact (good_test hM).preimage h.meas
  have hsep : MeasurableSet {x | Separated (s x).A (s x).B} := by
    simp only [fun x => (hs x).2.1,fun x => (hs x).2.2]
    exact test_const _
  exact hg.inter (hsep.inter ((measurableSet_lt measurable_const h.cut.fst).inter
    (measurableSet_lt h.cut.fst h.timeT.coe_nnreal_real)))

lemma quiet : MeasurableSet {x | (s x).Quiet} := by
  refine test_forall fun i => ?_
  change MeasurableSet ({x | ring (s x).n i (s x).rest}ᶜ)
  apply MeasurableSet.compl
  simp only [fun x => PriceTable.MeetingR.ring_read (h.reg x) i (s x).rest]
  exact PriceTable.MeetingR.ringRead_meas.preimage
    (((measurable_pi_apply i).comp h.measN).prodMk h.timeR)

lemma fits (V : Vacancy.Windows) : MeasurableSet {x | V.Fits (s x)} :=
  (test_const _).inter ((test_const _).inter ((test_const _).inter ((test_const _).inter
    ((h.startT.le (h.placed V.lo)).inter ((h.placed V.hi).le (Laid.const (post 0)))))))

lemma face : Laid fun x => Vacancy.face (s x).T (s x).o.1.toNNReal := by
  have hm := measurableSet_eq_fun (continuous_real_toNNReal.measurable.comp h.cut.fst)
    (measurable_const (a := (0 : Time)))
  have he : Laid (fun x => post (s x).rest) := Laid.after h.timeR.coe_nnreal_real.neg
  constructor
  · simp only [Vacancy.face,apply_ite time]
    exact Measurable.ite hm h.startT.1 he.1
  · simp only [Vacancy.face,apply_ite ofLex,apply_ite Prod.snd]
    exact Measurable.ite hm h.startT.2 he.2

def track (z : Vacancy.Trial) (p : History) (a b : Layer) (K : Set ℤ) : Prop :=
  ∀ c, IsLayer none c → a ≤ c → c ≤ b → p.site (z.place c) - z.o.2 ∈ K

omit h in
lemma track_iff (z : Vacancy.Trial) (p : History) {a b : Layer} (K : Set ℤ)
    (ha : IsLayer none a) (hab : a ≤ b) (hp : Correct none p (axis z.n)) :
    track z p a b K ↔ p.site (z.place a) - z.o.2 ∈ K ∧
      ∀ d ∈ p.steps, z.place a ≤ d.post → d.post ≤ z.place b → p.site d.post - z.o.2 ∈ K := by
  have hr (y : Layer) (hy : IsLayer none y) : ∃ c, IsLayer none c ∧ z.place c = y := by
    refine ⟨toLex (time y + z.rest,(ofLex y).2),?_,?_⟩
    · rcases hy with h'|h'|h'
      · rw [h']; exact .inl rfl
      · rw [h']; exact .inr (.inl rfl)
      exact (h'.1 rfl).elim
    · simp [Vacancy.Trial.place,time]
  have ex := stays_iff (place_layer z ha) ((place_le z).mpr hab) (steps_layer hp)
    {i | i - z.o.2 ∈ K}
  refine Iff.trans ?_ ex
  constructor
  · intro ht y hy
    obtain ⟨c,hc,rfl⟩ := hr y hy
    exact fun l r => ht c hc ((place_le z).mp l) ((place_le z).mp r)
  · exact fun ht c hc l r => ht _ (place_layer z hc) ((place_le z).mpr l) ((place_le z).mpr r)

lemma inWindow {a b : E → Layer} (i : Text) {c : E → Layer} (hc : Laid c) (K : Set ℤ) :
    MeasurableSet {x | (written none (a x) (b x) i (axis (s x).n)).site (c x) -
      (s x).o.2 ∈ K} :=
  ((site_test (a := a) (b := b) h.measX none i hc).sub h.cut.snd) (Set.to_countable K).measurableSet

lemma tested {u v : E → Layer} (hu : Laid u) (hv : Laid v) (i : Text)
    {a b d : Layer} (ha : IsLayer none a) (hab : a ≤ b) (K W : Set ℤ) :
    MeasurableSet {x |
      let p := written none (u x) (v x) i (axis (s x).n)
      Correct none p (axis (s x).n) →
      p.site ((s x).place d) - (s x).o.2 ∈ W ∧ track (s x) p a b K} := by
  let p := fun x => written none (u x) (v x) i (axis (s x).n)
  let c := fun (m : Move) x => m.1.post (axis (s x).n)
  have eq (x : E) (hp : Correct none (p x) (axis (s x).n)) :
      track (s x) (p x) a b K ↔ (p x).site ((s x).place a) - (s x).o.2 ∈ K ∧
        ∀ m ∈ i.2, (s x).place a ≤ c m x → c m x ≤ (s x).place b →
          (p x).site (c m x) - (s x).o.2 ∈ K := by
    rw [track_iff (s x) _ K ha hab hp]
    exact and_congr_right fun _ => List.forall_mem_map (l := i.2)
      (f := decide' none (axis (s x).n)) (P := fun e =>
        (s x).place a ≤ e.post → e.post ≤ (s x).place b → (p x).site e.post - (s x).o.2 ∈ K)
  have m (e : Move) : Laid (c e) := post_laid h.measX e.1
  have rd := fun {r} => h.inWindow (a := u) (b := v) i (c := r)
  simp only [p] at eq
  simp (config := {contextual := true}) only [eq]
  exact test_imp (correct_test h.measX hu hv none i)
    ((rd (h.placed d) W).inter ((rd (h.placed a) K).inter (test_forall fun e =>
      test_imp (test_const (e ∈ i.2)) (test_imp ((h.placed a).le (m e)) (test_imp ((m e).le (h.placed b))
        (rd (m e) K))))))

end Record

end TetrominoDeposition.Sh.Swap
