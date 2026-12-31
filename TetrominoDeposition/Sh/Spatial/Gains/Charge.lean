/-
Le Chen. T:sh-order, E:sh-variance-8. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Spatial.Gains.Local
public import TetrominoDeposition.Sh.Spatial.Gains.SiteMove
public import TetrominoDeposition.Sh.Spatial.Gains.Peak
public import TetrominoDeposition.Cell.PricesWaitCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment.Gains

open Graphical

universe u

/-- Every large bond has a counted endpoint. This permits a sum over
the near sites alone with the local test centred at the charged site. -/
lemma charge (hv : Vacancy.{u}) {x : Counts} (hx : good x) (hd : Cell.exactDepth x)
    {t s : Time} (hst : s ≤ t) {n : ℕ} (hn : 1 ≤ n) (a : ℤ)
    (hg : 0 < gainAt (arrival x t s n a) (AnchorTest.free x s)) :
    (contact x t s n a 32 ∧ gainAt (arrival x t s n a) (AnchorTest.free x s) ≤ 32) ∨
    ∃ (m : ℕ) (z : ℤ), atSite x t s n a (32 * 2^m) z ∧ jump x s z m ∧
      gainAt (arrival x t s n a) (AnchorTest.free x s) ≤ 32 * 2^m := by
  obtain ⟨i,hi⟩ := (peak hx hst n a).1
  let p := arrival x t s n a
  let f := AnchorTest.free x s
  let k := cut p
  let d := fun j => |f (j+1) - f j|
  let M := max (max (d (i-1)) (d i)) (max (d k) (d (k+1)))
  have hg' : gainAt p f ≤ 6 * (1 + M) := (hv.2 x hx hd t s hst n hn a i hi).1
  have hct : contact x t s n a (4 * (1+M)) := (hv.2 x hx hd t s hst n hn a i hi).2 hg
  by_cases hM : M ≤ 4
  · exact .inl ⟨Contacts.Contact.mono hct (by linarith only [hM]),
      hg'.trans (by linarith only [hM])⟩
  right
  obtain ⟨m,hlo,hhi⟩ := Cell.Competition.dyadic_level (L := 0) (d := M)
    (by simpa using lt_of_not_ge hM)
  rw [zero_add] at hlo hhi
  have hm : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  let H := 32 * (2:ℝ)^m
  have hc : contact x t s n a H :=
    Contacts.Contact.mono hct (by unfold H; linarith only [hm,hhi])
  have hg'' : gainAt p f ≤ H := hg'.trans (by unfold H; linarith only [hm,hhi])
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
    · exact ⟨m,k,⟨hc,hk.1⟩,⟨k+1,by rw [abs_le]; constructor <;> omega,h⟩,hg''⟩
    · exact ⟨m,k+1,⟨hc,hk.2⟩,⟨k+1+1,by rw [abs_le]; constructor <;> omega,h⟩,hg''⟩

end TetrominoDeposition.Sh.AnchorMoment.Gains
