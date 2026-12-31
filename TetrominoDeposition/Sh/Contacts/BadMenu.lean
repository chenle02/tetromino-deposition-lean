/-
Le Chen. T:sh-order. At a fixed cut the bad part pays the dyadic tail and the
complement pays once for each menu entry. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.BadGate
public import TetrominoDeposition.Sh.Contacts.DrawMenu

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (TestList failed gate)

/-- Apply the redraw hypothesis at the one switch read in the prefix.
On a contact with no failure the successful change can be any entry
in the prescribed menu. No measurable choice of entry is required. -/
lemma bad_menu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hc : MarkedClocks 1 P N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) {s t : Time} (hst : s ≤ t)
    {A B : Sources} (hAB : Separated A B) (a : ℤ) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ)
    {m d : ℕ} (S : ℤ → Set ℤ) (l v : Fin m → Time)
    (hlv : ∀ j, l j ≤ v j) (hvs : ∀ j, v j ≤ s)
    {ε : ℝ≥0∞} (hε₀ : ε ≠ 0) (hε : ε ≠ ∞)
    {om c₀ K c h J D c' : ℝ}
    {lev : ℤ → ℕ → ℕ} {u : ℤ → ℕ → Time} {z : ℤ → ℕ → ℤ}
    {F : ℤ → ℕ → Set ClockField}
    (htests : ∀ i, TestList P N (fun _ => full) s i om c₀ K c h
      (lev i) (u i) (z i) (fun _ => univ) (F i))
    (hred : ∀ (i : ℤ) (U : Set ClockField), MeasurableSet U →
      let H := gate N (fun _ => full) s U
      let E := {p | fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)}
      (∫⁻ p in H ∩ E, weight (N p) t A B a h k s ∂P) ≤
        ∑' j : ℕ, if h ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
            (∫⁻ p in H, weight (N p) t A B a (D * 2^j) k s ∂P) else 0)
    (win : ∀ᵐ x ∂P, ∀ i : ℤ,
      opposite (priced (N x) t s A B a i) (priced (N x) t s A B a (i+1)) →
      (∀ y : ℤ, total (N x) t s A B a y ≤ total (N x) t s A B a i + (h : WithBot ℝ) ∧
        total (N x) t s A B a y ≤ total (N x) t s A B a (i+1) + (h : WithBot ℝ)) →
      fieldOf (N x) full ∉ failed s (fun _ => univ) (F i) →
      ∃ (j : Fin m) (b : ℤ), |b-i| ≤ (d : ℤ) ∧
        ε ≤ P {y | weight (N x) t A B a h k s ≤ charge (countsOf (redraw (S b) (l j) (v j)
          (fieldOf (N x) full) (fieldOf (N y) full))) t A B a L R k X (s : ℝ)}) :
    (∫⁻ p, weight (N p) t A B a h k s ∂P) ≤
      (ε⁻¹ * ((m : ℝ≥0∞) * ((2*d+1 : ℕ) : ℝ≥0∞))) *
        (∫⁻ p, charge (N p) t A B a L R k X (s : ℝ) ∂P) +
      ∑' j : ℕ, if h ≤ D * 2^j then
        ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
          (∫⁻ p, weight (N p) t A B a (D * 2^j) k s ∂P) else 0 := by
  obtain ⟨E,mE,hE,hbad⟩ := bad_gate_sum hp hc.1 hst hAB a k htests hred
  let W := fun x => weight (N x) t A B a h k s
  change (∫⁻ p, W p ∂P) ≤ _
  rw [← lintegral_add_compl W mE, add_comm]
  refine add_le_add ?_ hbad
  rw [← lintegral_indicator mE.compl, mul_assoc ε⁻¹]
  refine le_trans (b := ε⁻¹ * (ε * ∫⁻ x, Eᶜ.indicator W x ∂P)) ?_ ?_
  · rw [ENNReal.inv_mul_cancel_left hε₀ hε]
  refine mul_le_mul_right (draw_menu hc hp hs hst hAB a L R k X
    (D := d) S l v hlv hvs hε (Eᶜ.indicator W) ?_) _
  filter_upwards [win,(depth_and_good hc.1).2] with x hx hn hpos
  have he : x ∈ Eᶜ := by
    by_contra hg
    exact hpos (indicator_of_notMem hg _)
  rw [indicator_of_mem he] at hpos ⊢
  have hcon : Contact (N x) t s A B a h := by
    by_contra hno
    unfold W weight at hpos
    rw [indicator_of_notMem (show s ∉ {r | Contact (N x) t r A B a h} from hno)] at hpos
    exact hpos rfl
  obtain ⟨i,hi,hu⟩ := hcon
  have hf : fieldOf (N x) full ∉ failed s (fun _ => univ) (F i) :=
    fun hf => he ((hE x hn).mpr ⟨i,hi,hf⟩)
  obtain ⟨j,b,hb,hp'⟩ := hx i hi hu hf
  exact ⟨j,b,i,hb,hi,hp'⟩

end TetrominoDeposition.Sh.Contacts
