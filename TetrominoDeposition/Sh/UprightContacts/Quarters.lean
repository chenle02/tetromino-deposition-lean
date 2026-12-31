/-
Le Chen. I5. Quarter prices by translating the offers in the right list. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical

universe u

private def shifted (B : Contacts.Sources) (r : Fin 4) : Contacts.Sources :=
  B.map fun z => (z.1, z.2 + (r.val : ℝ) / 4)

private lemma separated_shifted {A B : Contacts.Sources} (h : Contacts.Separated A B)
    (r : Fin 4) : IntegerContacts.Separated A (shifted B r) := by
  refine ⟨h.1, by simpa [shifted] using h.2.1, ?_⟩
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  exact h.2.2 x hx z hz

private lemma arrival_shifted (n : Counts) (t s : Time) (B : Contacts.Sources)
    (r : Fin 4) (i : ℤ) :
    IntegerContacts.arrivalScore n t s (shifted B r) i =
      Contacts.arrival n t s B i + (↑((r.val : ℝ) / 4) : WithBot ℝ) := by
  let g : WithBot ℝ → WithBot ℝ := fun x => x + (↑((r.val : ℝ) / 4) : WithBot ℝ)
  have hg : Monotone g := fun _ _ h => add_le_add h le_rfl
  unfold IntegerContacts.arrivalScore shifted Contacts.arrival
  rw [List.toFinset_map, Finset.sup_image]
  refine Eq.trans ?_ (Finset.apply_sup_eq_sup_comp_of_linearOrder (s := B.toFinset)
    (f := fun z => best (3/4) n full s t i z.1 + (z.2 : WithBot ℝ)) g hg (WithBot.bot_add _)).symm
  simp only [Function.comp_def, g, WithBot.coe_add, add_assoc]

private lemma priced_shifted (n : Counts) (t s : Time) (A B : Contacts.Sources)
    (q : ℤ) (r : Fin 4) :
    Contacts.priced n t s A B ((Int.divModEquiv 4).symm (q, r)) =
      IntegerContacts.priced n t s A (shifted B r) q := by
  have he : (((Int.divModEquiv 4).symm (q, r) : ℤ) : ℝ) / 4 =
      (r.val : ℝ) / 4 + (q : ℝ) := by
    rw [Int.divModEquiv_symm_apply]
    push_cast
    ring
  funext i
  refine Prod.ext rfl ?_
  dsimp only [Contacts.priced, IntegerContacts.priced]
  rw [he, WithBot.coe_add, arrival_shifted, add_assoc]

private lemma contact_shifted (n : Counts) (t s : Time) (A B : Contacts.Sources)
    (q : ℤ) (r : Fin 4) (h : ℝ) :
    Contacts.Contact n t s A B ((Int.divModEquiv 4).symm (q, r)) h ↔
      IntegerContacts.Contact n t s A (shifted B r) q h := by
  simp only [Contacts.Contact, IntegerContacts.Contact, Contacts.total, IntegerContacts.total,
    Contacts.Opposite, IntegerContacts.opposite, priced_shifted]

private lemma sum_quarters (f : ℤ → ℝ≥0∞) :
    (∑' a, f a) = ∑ r : Fin 4, ∑' q : ℤ, f ((Int.divModEquiv 4).symm (q, r)) := by
  rw [← (Int.divModEquiv 4).symm.tsum_eq f, tsum_prod', tsum_comm, tsum_fintype]

private lemma time_quarters (n : Counts) (t : Time) (A B : Contacts.Sources) (h : ℝ) :
    Contacts.time n t A B h =
      ∑ r : Fin 4, IntegerContacts.contactTime n t A (shifted B r) h := by
  unfold Contacts.time IntegerContacts.contactTime
  rw [sum_quarters]
  simp only [contact_shifted]

private lemma four_power (X : Fin 4 → ℝ≥0∞) (j : ℕ) :
    (∑ r, X r) ^ j ≤ 4 ^ j * ∑ r, X r ^ j := by
  obtain ⟨a, ha, hm⟩ := Finset.univ.exists_max_image X Finset.univ_nonempty
  calc
    _ ≤ (4 * X a) ^ j := by
      refine pow_le_pow_left ?_ j
      simpa using Finset.sum_le_card_nsmul Finset.univ X (X a) hm
    _ = 4 ^ j * X a ^ j := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_right (Finset.single_le_sum (f := fun r => X r ^ j)
      (fun _ _ => zero_le) ha) _

private lemma four_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Fin 4 → Ω → ℝ≥0∞) (j : ℕ) (M : ℝ≥0∞) (hm : ∀ r, AEMeasurable (X r) P)
    (hb : ∀ r, (∫⁻ ω, X r ω ^ j ∂P) ≤ M) :
    (∫⁻ ω, (∑ r, X r ω) ^ j ∂P) ≤ 4 ^ (j + 1) * M := by
  calc
    _ ≤ ∫⁻ ω, 4 ^ j * ∑ r, X r ω ^ j ∂P :=
      lintegral_mono fun ω => four_power (fun r => X r ω) j
    _ = 4 ^ j * ∑ r, ∫⁻ ω, X r ω ^ j ∂P := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum' _ fun r _ => (hm r).pow_const j]
    _ ≤ 4 ^ j * (4 * M) := by
      refine mul_le_mul_right ?_ _
      simpa using Finset.sum_le_card_nsmul Finset.univ
        (fun r => ∫⁻ ω, X r ω ^ j ∂P) M (fun r _ => hb r)
    _ = _ := by rw [pow_succ, mul_assoc]

/-- For each residue add its quarter to all offers in B. The four resulting contact times
use the same clocks, and the moment estimate needs no independence. -/
theorem quarters : IntegerMoments.{u} → UprightContactMoments.{u} := by
  intro H j hj
  obtain ⟨η, C, hη, hη', hC, bound⟩ := H j hj
  have hCC : C ≤ 4 ^ (j + 1) * C := le_mul_of_one_le_left hC.le (one_le_pow₀ (by norm_num))
  refine ⟨η, 4 ^ (j + 1) * C, hη, hη', hC.trans_le hCC, ?_⟩
  intro Ω _ P _ N hN t ht A B hAB h hh
  have Hs (r : Fin 4) := bound Ω P N hN t ht A (shifted B r) (separated_shifted hAB r) h hh
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨⟨q, r⟩, rfl⟩ := (Int.divModEquiv 4).symm.surjective a
    simp only [contact_shifted]
    exact (Hs r).1 q
  · simp_rw [time_quarters]
    exact Finset.aemeasurable_fun_sum _ fun r _ => (Hs r).2.1
  · simp_rw [time_quarters]
    refine (four_moment (fun r ω => IntegerContacts.contactTime (N ω) t A (shifted B r) h)
      j _ (fun r => (Hs r).2.1) (fun r => (Hs r).2.2)).trans ?_
    have h4 : ENNReal.ofReal ((4 : ℝ) ^ (j + 1)) = (4 : ℝ≥0∞) ^ (j + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [← h4, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC
        (Real.rpow_nonneg (zero_le_one.trans hh) _))) (hC.trans_le hCC).le)

end TetrominoDeposition.Sh.Upright
