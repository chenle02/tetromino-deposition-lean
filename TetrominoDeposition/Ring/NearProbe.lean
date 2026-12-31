/-
Le Chen. Centred indicators of sets translated by the launch anchor. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

def probe {L : ℕ} [NeZero L] (V : Finset (ZMod L)) (a x : ZMod L) : ℝ :=
  (if x-a ∈ V then 1 else 0) - V.card / (L : ℝ)

variable {L : ℕ} [NeZero L] (V : Finset (ZMod L))

private lemma probe_hits (e : Equiv.Perm (ZMod L)) :
    (∑ i, if e i ∈ V then (1 : ℝ) else 0) = V.card := by
  refine (Equiv.sum_comp e (fun y => if y ∈ V then (1 : ℝ) else 0)).trans ?_
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma probe_centered (e : Equiv.Perm (ZMod L)) :
    (∑ i, ((if e i ∈ V then 1 else 0) - V.card / (L : ℝ))) = 0 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [Finset.sum_sub_distrib, probe_hits, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_div_cancel₀ _ hL, sub_self]

lemma sum_probe_x (a : ZMod L) : (∑ x, probe V a x) = 0 :=
  probe_centered V (Equiv.subRight a)

lemma sum_probe_a (x : ZMod L) : (∑ a, probe V a x) = 0 :=
  probe_centered V (Equiv.subLeft x)

lemma sum_probe_sq (a : ZMod L) : (∑ x, probe V a x ^ 2) ≤ (V.card : ℝ) := by
  let p := V.card / (L : ℝ)
  have he (x : ZMod L) : probe V a x ^ 2 =
      (if x-a ∈ V then (1 : ℝ) else 0) - p^2 - (2*p) * probe V a x := by
    unfold probe p
    split <;> ring
  have hc : (∑ x : ZMod L, if x-a ∈ V then (1 : ℝ) else 0) = V.card :=
    probe_hits V (Equiv.subRight a)
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hc, ← Finset.mul_sum,
    sum_probe_x, mul_zero, sub_zero]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Testing a profile retains its total mass after centring, less the
mass outside the translating set. The identity also holds for signed profiles. -/
lemma sum_mul_probe (a : ZMod L) (d : Surface L) :
    (∑ x, d x * probe V a x) =
      (1 - V.card / (L : ℝ)) * (∑ x, d x) - ∑ x, if x-a ∈ V then 0 else d x := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold probe
  split <;> ring

end TetrominoDeposition.Ring
