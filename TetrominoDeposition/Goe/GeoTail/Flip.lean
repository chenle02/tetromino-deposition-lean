/-
Le Chen. T4 of the short route, tenth part: reflection of the rectangle in its diagonal. It
exchanges the two sides, the two boundary ratios and the two first-side events, so a statement
for exits along the bottom gives the one for exits along the left side.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Exit
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-- The slot that is seen at l after the reflection. -/
def flipSlot : Slot n m → Slot m n :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim (fun k => .inl k) fun c => .inr (.inr c.swap))

/-- The reflected configuration. -/
def flip (x : Slot m n → ℕ) : Slot n m → ℕ := fun l => x (flipSlot l)

lemma flipSlot_flipSlot (l : Slot n m) : flipSlot (flipSlot l) = l := by
  rcases l with l | l | l <;> rfl

lemma flipSlot_injective : Function.Injective (flipSlot : Slot n m → Slot m n) :=
  Function.LeftInverse.injective flipSlot_flipSlot

/-- **The height of the reflected configuration.** -/
theorem height_flip (x : Slot m n → ℕ) (p q : ℕ) : height (flip x) q p = height x p q := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rw [height, height]
    | succ q iq => rw [height, height, iq]; rfl
  | succ p ip =>
    induction q with
    | zero => rw [height, height, ip]; rfl
    | succ q iq =>
      rw [height_step, height_step, iq, ip, max_comm]; rfl

lemma noLeft_flip (x : Slot m n → ℕ) : noLeft (flip x) = flip (noBot x) := by
  funext l
  rcases l with l | l | l <;> rfl

lemma noBot_flip (x : Slot m n → ℕ) : noBot (flip x) = flip (noLeft x) := by
  funext l
  rcases l with l | l | l <;> rfl

lemma cells_flip (x : Slot m n → ℕ) (p q : ℕ) : cellsOf (flip x) q p = cellsOf x p q := rfl

lemma grow_flip (c : ℕ → ℕ → ℕ) (p q : ℕ) : grow (fun a b => c b a) q p = grow c p q := by
  induction p generalizing q with
  | zero => rw [grow_left, grow_zero]
  | succ p ip =>
    induction q with
    | zero => rw [grow_left, grow_zero]
    | succ q iq => rw [grow_step, grow_step, iq, ip, max_comm]

/-- **The law of the reflected configuration**: the two boundary ratios are exchanged. -/
theorem flip_law {a b s : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) (hs : 0 ≤ s ∧ s < 1) :
    (model m n a b s).map flip = model n m b a s := by
  have pr (l : Slot m n) : IsProbabilityMeasure (geo (ratio a b s l)) := by
    rcases l with l | l | l
    exacts [geo_prob ha.1 ha.2, geo_prob hb.1 hb.2, geo_prob hs.1 hs.2]
  have : IsProbabilityMeasure (model m n a b s) := by unfold model; infer_instance
  have ind : iIndepFun (fun (l : Slot m n) (x : Slot m n → ℕ) => x l) (model m n a b s) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have ind' := ind.precomp (flipSlot_injective (m := m) (n := n))
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    fun l : Slot n m => (measurable_pi_apply (flipSlot l)).aemeasurable).1 ind'
  refine h.trans ?_
  unfold model
  congr 1
  funext l
  refine ((measurePreserving_eval (fun l => geo (ratio a b s l)) (flipSlot l)).map_eq).trans ?_
  rcases l with l | l | l <;> rfl

end TetrominoDeposition.Goe.GeoTail
