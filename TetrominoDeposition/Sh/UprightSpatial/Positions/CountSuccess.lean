/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountSuccess.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountMenu

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t r : Time}

open Cell (ClockField fieldOf clocksOf clocks_meas)
open Cell.BoxRedraw (redraw redraw_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas redraw_lintegral)
open Cell.FixedCount (budget charge)
open BarTest (band)
variable {W : Counts → ℤ} {h a : ℝ} {d j : ℕ} {i : ℤ}

open Cell.Redraw (TestList failed)

private lemma cancel_chance (x : ℝ) {a b : ℝ≥0∞} (h : ENNReal.ofReal (Real.exp (-x)) * a ≤ b) :
    a ≤ ENNReal.ofReal (Real.exp x) * b := by
  calc
    _ = ENNReal.ofReal (Real.exp x) * (ENNReal.ofReal (Real.exp (-x)) * a) := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
        add_neg_cancel,Real.exp_zero,ENNReal.ofReal_one,one_mul]
    _ ≤ _ := mul_le_mul_right h _

lemma successes (hp : PathMaxima) (hs : ScoreMaxima)
    (hc : MarkedClocks 1 μ N (fun _ => full)) (hn : ∀ᵐ x ∂μ, good (N x))
    (hW : Measurable W) (hwins : ∀ n, good n → W n ∈ sites n t r 0)
    {m : ℕ} {S R ℓ : Time} {w V b ρ C om δ K c : ℝ} (hm : 0 < m)
    (hR : R = h.toNNReal + (m:Time)*ℓ) (hS : S = t-r+R) (ht : S ≤ t)
    (hh : 296 ≤ h) (hℓ : h ≤ (ℓ:ℝ)) (hw : w+1 ≤ h)
    (hv : 0 ≤ V) (hb : 0 < b) (hb' : b ≤ 1/2) (hbig : 10^7*h ≤ b*ℓ)
    (ha : h + 3.001*b*ℓ ≤ a) (hd : 2*⌈700*(R:ℝ)⌉₊ + 1 ≤ d)
    (hd' : m*(2*⌈300*(R:ℝ)⌉₊+1) ≤ d)
    (H : IntegerContacts.Screen μ N m S R ℓ i h w V b ρ C om δ K c) (j : ℕ) :
    ∃ (G : Fin d → Set Ω) (l : ℕ → ℕ) (u : ℕ → Time) (z : ℕ → ℤ) (F : ℕ → Set ClockField),
      (∀ q, MeasurableSet (G q)) ∧
      TestList μ N (fun _ => full) S i om δ K c h l u z (fun _ => univ) F ∧
      (∀ᵐ x ∂μ, ((∃ q, x ∈ G q) → i ∈ sites (N x) t r h) ∧
        (i ∈ sites (N x) t r h → (∃ q, x ∈ G q) ∨ fieldOf (N x) full ∈ failed S (fun _ => univ) F)) ∧
      ∀ q, charge μ (G q) (fun x => count (N x) t r h) 0 j ≤
        ENNReal.ofReal (Real.exp (1.2*ℓ*ρ)) * byWinner μ N t r j a (W ∘ N) d i := by
  obtain ⟨l,u,z,F,hF,hpass⟩ := H
  have hdO : Fintype.card (Options m R) ≤ d := by simpa [Options] using hd'
  let _ : Nonempty (Options m R) := ⟨(⟨0,hm⟩,⟨0,by omega⟩)⟩
  let f := Fin.castLE hdO ∘ Fintype.equivFin (Options m R)
  let g := Function.invFun f
  have hg : Function.Surjective g :=
    Function.invFun_surjective ((Fin.castLE_injective hdO).comp (Fintype.equivFin _).injective)
  choose G mG hG hcost using fun q : Fin d =>
    draw_piece hp hs hc hn hW t r h a d j i (band (centre m R i (g q)) w)
      (show start S ℓ h (g q).1 ≤ start S ℓ h (g q).1+ℓ from le_self_add)
      (ε := ENNReal.ofReal (Real.exp (-(1.2*ℓ*ρ)))) ENNReal.ofReal_ne_top
  refine ⟨G,l,u,z,F,mG,hF,?_,fun q => cancel_chance _ (hcost q)⟩
  filter_upwards [hpass,hn,ae_all_iff.mpr hG] with x hx hxg hall
  refine ⟨fun ⟨q,hq⟩ => (hall q).1 hq,fun hi => ?_⟩
  by_cases hfail : fieldOf (N x) full ∈ failed S (fun _ => univ) F
  · exact Or.inr hfail
  obtain ⟨_,H,hready⟩ := hx hfail
  obtain ⟨q,hq⟩ := menu hp hs hxg hwins hR hS ht hh hℓ hw hv hb hb' hbig ha hd H hready hi
  obtain ⟨p,rfl⟩ := hg q
  exact Or.inl ⟨p,(hall p).2 hi hq⟩

end TetrominoDeposition.Sh.UprightSpatial.Positions
