/-
Le Chen. T:sh-order. At the switch the neighbouring site moves in the first h
units (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.AnchorContactsTarget
public import TetrominoDeposition.Cell.ContactWait
public import TetrominoDeposition.Cell.SlabList

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Cell (ClockField fieldOf)
open Cell.Redraw (TestList failed)
open Cell.ContactWait (silentAt silent_local silent_prob)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s : Time} {om h : ℝ}

lemma mobile_list (hc : MarkedClocks 1 P N (fun _ => full)) (ho : 0 < om)
    (ho' : om < 1) (hh : 1 ≤ h) (hs : h.toNNReal ≤ s) (i : ℤ) :
    ∃ (l : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
      TestList P N (fun _ => full) s i om 1 (1+1) (1/2) h l u z (fun _ => univ) F ∧
      ∀ n : Counts, good n → fieldOf n full ∉ failed s (fun _ => univ) F →
        ∃ r ∈ Ioc (s-h.toNNReal) s, ring n (i+1) r := by
  have h0 := zero_le_one.trans hh
  obtain ⟨l,u,z,F,hT,havoid⟩ := Cell.Slab.list_of_tests ho ho'
    (c₀ := 1) (h := h) (K := 1) le_rfl (c := 1) zero_lt_one (μ := P) (N := N)
    (M := fun _ => full) (s := s) i (fun _ : Unit => h) (fun _ => s)
    (fun _ => i+1) (fun _ => silentAt s h.toNNReal i)
    (fun _ => hh) (fun _ => by simp) (fun _ => le_rfl)
    (fun _ => by rw [one_mul]; exact silent_local le_rfl h0 _)
    (fun _ => by
      rw [silent_prob hc hs]
      simp only [show ((1:unitInterval):ℝ) = 1 from rfl,one_mul,Real.coe_toNNReal _ h0]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
        (by simpa using Real.rpow_le_rpow_of_exponent_le hh (show 1-om ≤ 1 by linarith only [ho])))))
    (fun j => by
      refine le_trans (b := (1:ℕ∞)) ?_ ?_
      · exact Set.encard_le_one_iff_subsingleton.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
      · simp only [one_mul,Real.rpow_one]
        exact_mod_cast (show 1 ≤ ⌈1+(2:ℝ)^j⌉₊ from Nat.ceil_pos.mpr (by positivity)))
  refine ⟨l,u,z,F,hT,?_⟩
  intro n hn hx
  have ha := havoid _ hx ()
  have hreg := (Cell.decomposition n hn.1 full).2 true |>.1
  by_contra hnoring
  have hnone : ∀ r ∈ Ioc (s-h.toNNReal) s,
      ¬ cover (Cell.stream true n full) (Cell.marks full) (i+1) r := by
    intro r hr hcov
    exact hnoring ⟨r,hr,((Cell.stream_ring hn.1 full true).mp (Cell.cover_iff.mp hcov)).1⟩
  have he := (Cell.silent_iff hreg tsub_le_self).mp hnone
  apply ha
  change Cell.stream true n full (i+1) s - Cell.stream true n full (i+1) (s-h.toNNReal) = 0
  rw [he,tsub_self]

end TetrominoDeposition.Sh.Contacts
