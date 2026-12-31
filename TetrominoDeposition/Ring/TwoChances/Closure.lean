/-
Le Chen. Two chances to exceed a level (row 4, unit 4F): the closure. E:rc-two from the
crossing lemma (unit 4E) under duplication and from the independence of the two arcs under
splitting; E:rc-levels from the law equality off I₁ and from L:rc-join at D = 1. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.TwoChances.Indep
public import TetrominoDeposition.Ring.Crossing.Proof
public import TetrominoDeposition.Ring.ConditionalJoin.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances

namespace TwoChances

variable {L : ℕ} [NeZero L]

/-- Under duplication, a word whose paths missing I₁ stay below the level
does not win: the crossing lemma gives a winning path missing one arc, and
the twin symmetry moves a path missing I₀ to one missing I₁. -/
lemma dup_not_wins (hL : 6 ≤ L) {r : Time} {D : List (Background (2*L))} (hs : Standing L r D)
    {n : Counts} (hn : regular n) (b : Cell.Bits) {bb Pr E F v s : ℝ} (hbb : 0 < bb)
    (hPr : 0 ≤ Pr) (hE : 0 ≤ E) (hF : 0 ≤ F) (hs0 : s ≤ 0)
    (hratio : (L : ℝ) / (12 * bb) ≥ 4 * Pr + 4 * F + E)
    (ha : ∀ w : Time → List (Letter (2*L)), Chronological r w →
      (∀ T : Time, T ≤ r → part L (w T) = outer D T) → Bounds L bb E F v r w)
    {f g : Surface (2*L)} (hf : ∀ z, f z ∈ Icc (-Pr) 0) (hg : ∀ z, g z ∈ Icc (-Pr) 0)
    (hm : missBelow (fam L D false n b r) (v * r + s)) :
    ¬ wins none f g (v * r + s) (fam L D false n b r) := by
  intro hw
  have hch := fam_chronological hs false hn b
  have hB := ha (fam L D false n b) hch (fun T _ => fam_part hs false n b T)
  obtain ⟨x, y, q, V, ht, hlt, hV⟩ :=
    crossing L hL bb Pr E F v s hbb hPr hE hF hs0 hratio f g hf hg r _ hch hB.1 hB.2 hw
  have hq : v * r + s < q := by linarith [(hf x).2, (hg y).2]
  rcases hV with h0 | h1
  · obtain ⟨ht', hV'⟩ := dup_side (by omega) hs ht h0
    exact absurd (hm _ _ q _ ht' hV') (not_le.mpr hq)
  · exact absurd (hm x y q V ht h1) (not_le.mpr hq)

lemma compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G F : Set Ω} (hG : MeasurableSet G) (hF : NullMeasurableSet F P) (h : P G = P F) {x : ℝ}
    (hc : P.real Fᶜ ≤ x) : P.real Gᶜ ≤ x := by
  have e1 : P.real G = P.real F := by rw [measureReal_def, measureReal_def, h]
  rw [probReal_compl_eq_one_sub hG, e1, ← probReal_compl_eq_one_sub₀ hF]
  exact hc

end TwoChances

/-- 4F · TwoChances, proved. -/
theorem twoChancesBound.{u} : TwoChancesBound.{u} := by
  intro α hα
  obtain ⟨hex, hcj⟩ := conditionalJoin.{u} α hα
  refine ⟨hex, ?_⟩
  intro B t₀ a R A c hB hA hc Cj pj hCj hpj
  obtain ⟨Kc, q, hK1, hq1, hjoin⟩ := hcj B t₀ a R A c hB hA hc 1 Cj pj le_rfl hCj hpj
  set u : ℝ := max 1 (Real.log (4 * Kc)) with hu_def
  have hu1 : 1 ≤ u := le_max_left _ _
  have hK0 : 0 < Kc := by linarith
  have hKe : Kc * Real.exp (-u) ≤ 1 / 4 := by
    have h1 : Real.exp (-u) ≤ (4 * Kc)⁻¹ :=
      calc Real.exp (-u) ≤ Real.exp (-Real.log (4 * Kc)) :=
            Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
        _ = (4 * Kc)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    calc Kc * Real.exp (-u) ≤ Kc * (4 * Kc)⁻¹ := mul_le_mul_of_nonneg_left h1 hK0.le
      _ = 1 / 4 := by field_simp
  have huq : 1 ≤ u ^ q := Real.one_le_rpow hu1 (by linarith)
  refine ⟨Kc * u ^ q, max t₀ (Kc * u ^ q), by nlinarith, le_max_left _ _, ?_⟩
  intro Ω _ P _ N K hmc v hpen hjn L _ hL6 r hS D hout hcells hflags hpos bb Pr E F Δ p hbb hPr
    hE hF hΔ hratio ha word hp Φ
  have hs : Standing L r D := ⟨hout, hcells, hflags, hpos⟩
  have hreg := regular_ae hmc.1
  refine ⟨?_, ?_, ?_⟩
  · -- E:rc-two
    intro f g hf hg s hs1 hs2
    have hdup : Φ s ≤ P.real {ω | ¬ wins none f g (v * r + s) (word false ω)} := by
      calc Φ s = P.real {ω | missBelow (fam L D true (N ω) (K ω) r) (v * r + s)} := rfl
        _ = P.real {ω | missBelow (fam L D false (N ω) (K ω) r) (v * r + s)} :=
          (law_miss hmc hs r _).symm
        _ ≤ P.real {ω | ¬ wins none f g (v * r + s) (word false ω)} := by
          refine real_mono_ae ?_
          filter_upwards [hreg] with ω hω hm
          exact dup_not_wins hL6 hs hω (K ω) hbb hPr hE hF hs2 hratio ha hf hg hm
    have hsplit : P.real {ω | ¬ wins none f g (v * r + s) (word true ω)} ≤ Φ (s + 2 * Pr) ^ 2 := by
      calc P.real {ω | ¬ wins none f g (v * r + s) (word true ω)}
          ≤ P.real {ω | allBelow (fam L D true (N ω) (K ω) r) (v * r + (s + 2 * Pr))} := by
            refine measureReal_mono fun ω hω x y q V ht => ?_
            have hnw : ¬ (v * r + s < f x + (q : ℝ) + g y) := fun hlt =>
              hω ((wins_iff f g _ _).mpr ⟨x, y, q, V, ht, hlt⟩)
            linarith [(hf x).1, (hg y).1]
        _ ≤ P.real {ω | missBelow (fam L D true (N ω) (K ω) r) (v * r + (s + 2 * Pr))} ^ 2 :=
          split_side hmc (by omega) hs _
    linarith
  · -- the first bound of E:rc-levels
    calc p ≤ P.real {ω | allBelow (word false ω) (v * r - Δ)} := hp
      _ ≤ P.real {ω | missBelow (fam L D false (N ω) (K ω) r) (v * r - Δ)} :=
        measureReal_mono fun ω (h : allBelow _ _) x y q V ht _ => h x y q V ht
      _ = P.real {ω | missBelow (fam L D true (N ω) (K ω) r) (v * r - Δ)} := law_miss hmc hs r _
      _ = Φ (-Δ) := by simp only [Φ, sub_eq_add_neg]; rfl
  · -- the second bound of E:rc-levels
    intro hU hUΔ
    have hT : Kc * u ^ q ≤ ((r : Time) : ℝ) - ((0 : Time) : ℝ) := by
      rw [NNReal.coe_zero, sub_zero]; exact (le_max_right _ _).trans hS
    have hJ : Kc * B (((r : Time) : ℝ) - ((0 : Time) : ℝ)) ^ 2 * u ^ q ≤ ((L / 16 : ℕ) : ℝ) := by
      rw [NNReal.coe_zero, sub_zero]; linarith
    obtain ⟨hFm, hFc, hall⟩ := hjoin Ω P N K hmc hpen hjn 0 r zero_le 0 u hu1 hT
    obtain ⟨hGm, -, hPG, -, -⟩ := hall (2*L) (by omega) (J_inj hJ)
    refine le_trans ?_ (compl_le hGm hFm hPG (hFc.trans hKe))
    refine real_mono_ae ?_
    filter_upwards [hreg] with ω hω hm hGω
    refine level_event hs hω (K ω) ?_ hJ ?_ hGω hm
    · show |((0 : ℤ) : ℝ) - 0| ≤ _
      simp only [Int.cast_zero, sub_zero, abs_zero, one_mul]
      positivity
    · rw [NNReal.coe_zero, sub_zero]
      nlinarith

end TetrominoDeposition.Ring
