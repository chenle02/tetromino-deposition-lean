/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/Charge.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Local
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteMove
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Peak
public import TetrominoDeposition.Cell.PricesWaitCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

/-- Every large bond has a counted endpoint. This permits a sum over
the near sites alone with the local test centred at the charged site. -/
lemma charge (hv : Vacancy.{u}) {x : Counts} (hx : good x) (hd : Cell.exactDepth x)
    {t s : Time} (hst : s ≤ t) {n : ℕ} (hn : 1 ≤ n) (a : ℤ)
    (hg : 0 < gainAt x t s n a) :
    (contact x t s n a 32 ∧ gainAt x t s n a ≤ 32) ∨
    ∃ (m : ℕ) (z : ℤ), atSite x t s n a (32 * 2^m) z ∧ jump x s z m ∧
      gainAt x t s n a ≤ 32 * 2^m := by
  obtain ⟨i,hi⟩ := (peak hx hst n a).1
  let p := arrival x t s n a
  let f := BarTest.free x s
  let k := cut p
  let d := fun j => |f (j+1) - f j|
  let M := max (max (d (i-1)) (d i)) (max (d (k-1)) (d k))
  have hg' : gainAt x t s n a ≤ 6 * (1 + M) := (hv.2 x hx hd t s hst n hn a i hi).1
  have hct : contact x t s n a (4 * (1+M)) := (hv.2 x hx hd t s hst n hn a i hi).2 hg
  by_cases hM : M ≤ 4
  · exact .inl ⟨IntegerContacts.Contact.mono hct (by linarith only [hM]),
      hg'.trans (by linarith only [hM])⟩
  right
  obtain ⟨m,hlo,hhi⟩ := Cell.Competition.dyadic_level (L := 0) (d := M)
    (by simpa using lt_of_not_ge hM)
  rw [zero_add] at hlo hhi
  have hm : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  let H := 32 * (2:ℝ)^m
  have hc : contact x t s n a H :=
    IntegerContacts.Contact.mono hct (by unfold H; linarith only [hm,hhi])
  have hg'' : gainAt x t s n a ≤ H := hg'.trans (by unfold H; linarith only [hm,hhi])
  have hi' : atSite x t s n a H i := ⟨hc,by
    rw [hi]
    exact WithBot.coe_le_coe.mpr (sub_le_self _ (by unfold H; positivity))⟩
  have hk := boundary_counted hx hst hn hi hg hc
  rcases lt_max_iff.mp hlo with h | h
  · rcases lt_max_iff.mp h with h | h
    · refine ⟨m,i,hi',⟨i-1,by rw [abs_le]; constructor <;> omega,?_⟩,hg''⟩
      dsimp only [d] at h
      rw [sub_add_cancel,abs_sub_comm] at h
      exact h
    · exact ⟨m,i,hi',⟨i+1,by rw [abs_le]; constructor <;> omega,h⟩,hg''⟩
  · rcases lt_max_iff.mp h with h | h
    · refine ⟨m,k,⟨hc,hk.1⟩,⟨k-1,by rw [abs_le]; constructor <;> omega,?_⟩,hg''⟩
      dsimp only [d] at h
      rw [sub_add_cancel,abs_sub_comm] at h
      exact h
    · exact ⟨m,k,⟨hc,hk.1⟩,⟨k+1,by rw [abs_le]; constructor <;> omega,h⟩,hg''⟩

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
