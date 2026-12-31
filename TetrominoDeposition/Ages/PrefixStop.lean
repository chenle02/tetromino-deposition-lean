/-
Le Chen. First prefix excess on a finite grid and passage to real times. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PrefixStopCut
public import TetrominoDeposition.Ages.StopSum
public import TetrominoDeposition.Ages.GridLimit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {t T : ℝ}

lemma prefix_stop_finite (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : 0 ≤ t) (hT : t ≤ T) (F : Finset ℤ) (y : ℤ) (A B : ℝ)
    (hs : ∀ s ∈ Icc 0 t, ∀ i ∈ F, 1/2 ≤ X.law.real (X.success s (T-s) 0 B i y))
    {G : Finset ℝ} (hg : ∀ s ∈ G, s ∈ Icc 0 t) :
    X.law.real (⋃ p : G, X.prefixAt A F p) ≤
      2*X.law.real {ω | A-B < X.score 0 T 0 y ω - T*X.speed 0} := by
  let E := fun p : G => X.prefixAt A F p
  let D := {ω | A-B < X.score 0 T 0 y ω - T*X.speed 0}
  have hm (p : G) : X.Reads (X.past p) (firstOn E p) := by
    refine firstOn_reads p fun q hq => ?_
    exact prefixAt_reads h hk (hg _ q.property).1 hq A F
  have hd : NullMeasurableSet D X.law :=
    (prefix_site_reads h hk (ht.trans hT) le_rfl (A-B) y).nullSet (X.clock_cut h T).1
  have hn (p : G) := (hm p).nullSet (X.clock_cut h p).1
  have hb (p : G) : X.law.real (firstOn E p ∩ Dᶜ) ≤ 1/2 * X.law.real (firstOn E p) := by
    have hp := hg _ p.property
    have he : X.law.real (firstOn E p) * (1/2) ≤ X.law.real (firstOn E p ∩ D) :=
      prefix_stop_cut h hk hp.1 (hp.2.trans hT) (hm p) (fun _ h' => h'.1) (hs _ hp)
    have ha := measureReal_inter_add_sdiff₀ (s := firstOn E p) hd
    rw [sdiff_eq] at ha
    linarith only [he,ha]
  change X.law.real (⋃ p, E p) ≤ 2*X.law.real D
  linarith only [stop_compare hn hb]

lemma prefix_stop (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : 0 ≤ t) (hT : t ≤ T) (F : Finset ℤ) (y : ℤ) (A B : ℝ)
    (hs : ∀ s ∈ Icc 0 t, ∀ i ∈ F, 1/2 ≤ X.law.real (X.success s (T-s) 0 B i y)) :
    X.law.real (X.prefixExcess t A F) ≤
      2*X.law.real {ω | A-B < X.score 0 T 0 y ω - T*X.speed 0} := by
  let U := fun n => ⋃ p : suffixGrid t n, X.prefixAt A F p
  have hm (n : ℕ) : X.Reads (X.past t) (U n) := by
    refine reads_iUnion fun p => ?_
    have hp := suffixGrid_bounds ht p.property
    exact prefixAt_reads h hk hp.1 hp.2 A F
  refine (reads_eventual_bound hm (fun n => prefix_stop_finite h hk ht hT F y A B hs
    (fun _ hp => suffixGrid_bounds ht hp)) ?_ ?_).2
  · intro n ω hω
    obtain ⟨p,hp⟩ := mem_iUnion.mp hω
    exact ⟨p,suffixGrid_bounds ht p.property,hp⟩
  filter_upwards [hk.1] with ω hω hw
  obtain ⟨m,p,hp,he⟩ := prefix_grid hω.1 hω.2 hw
  filter_upwards [eventually_ge_atTop m] with n hn
  exact mem_iUnion.mpr ⟨⟨p,suffixGrid_mono t hn hp⟩,he⟩

end TetrominoDeposition.Ages.Diagram
