/-
Le Chen. Square V.3 Chapter 20. A fixed number of integer bins covers the window. Apply the
lower tail at the long scale before thinning the packed paths.
-/
module

public import TetrominoDeposition.Sh.PanelBands.LocalLoss
public import TetrominoDeposition.Shells.Interior.CheapWindow
public import TetrominoDeposition.Shells.Diameter.PowerRatios

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.PanelBands

open Graphical Shells
open Variables (Scales)
open Cell (AxisZ)
open Diameter (grid grid_cover)
universe u

variable {S : Scales} {g : ℝ → ℝ} {v k d r t₀ : ℝ}

lemma bins_cover (hs : S.Physical g) (hd : 0 < d) (D : ℝ) :
    ∃ l : ℕ, ∀ᶠ s : ℝ in atTop, ∀ y : ℤ, ∃ c : Fin l → ℤ,
      ∀ x ∈ siteWindow y (D*S.W s), ∃ j, x ∈ siteWindow (c j) (d*S.W s) := by
  let A := 2*D/d + 1
  let I := grid A
  refine ⟨I.card,?_⟩
  filter_upwards [hs.grow.eventually_ge_atTop 1,hs.grow.eventually_ge_atTop (2/d)]
    with s hb hb' y
  let w := d*S.W s/2
  have hw : 1 ≤ w := by
    have he := (div_le_iff₀' hd).mp hb'
    have h₁ : S.B s ≤ S.W s := by
      change S.B s ≤ S.B s ^ 2
      nlinarith only [hb]
    unfold w
    linarith only [he,mul_le_mul_of_nonneg_left h₁ hd.le]
  have hwp := zero_lt_one.trans_le hw
  let e := Fintype.equivFinOfCardEq (α := ↥I) (Fintype.card_coe I)
  refine ⟨fun j => y + ⌊((e.symm j).val:ℝ) * w⌋,?_⟩
  intro x hx
  let z := (x:ℝ)-y
  have hz : |z| ≤ (A-1)*w := by
    have : (A-1)*w = D*S.W s := by
      dsimp only [A,w]
      field_simp
      ring
    rw [this]
    exact hx
  obtain ⟨hj,hj'⟩ := grid_cover hwp hz
  let j : I := ⟨_,hj⟩
  refine ⟨e j,?_⟩
  change |(x:ℝ) - ((y + ⌊((e.symm (e j)).val:ℝ) * w⌋:ℤ):ℝ)| ≤ _
  rw [Equiv.symm_apply_apply,Int.cast_add]
  let u := (j.val:ℝ)*w
  have hu : |(x:ℝ) - y - u| ≤ w := hj'
  have h₂ : 2*w = d*S.W s := by unfold w; ring
  change |(x:ℝ) - ((y:ℝ) + (⌊u⌋:ℝ))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    Int.floor_le u,Int.lt_floor_add_one u,hw,h₂]

lemma start_mem {a b : ℝ} {X : AxisZ} {J : Set ℤ} {p : History}
    (hp : p.Across X none (before a) (after b)) (hc : p.Confined none J) :
    p.start ∈ J := by
  rw [Diameter.splice_start (CuttingPlanarity.cutting X) hp.1]
  exact hc _ (Variables.on_first hp.1)

lemma lower_cost (hs : S.Physical g) (hd : 0 < d) (hr : 0 < r) (hk : 0 < k)
    (htail : Tail.{u} S v k d r t₀) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, a+t ≤ 0 → ∀ y : ℤ,
      ∀ J : Set ℤ, J ⊆ siteWindow y (D*S.W t) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        (P.prod P).real {ω | ∃ p, BoxCrossing v a (a+t) (-(R*S.B t)) J (sample N ω) p} ≤ ε := by
  obtain ⟨l,hl⟩ := bins_cover hs hd D
  let z := -(((l:ℝ)/ε + 1)/r)
  have hz : z < 0 := by unfold z; exact neg_neg_of_pos (by positivity)
  have hsmall : l * Real.exp (r*z-k) ≤ ε := by
    rw [show r*z-k = -(l/ε+1+k) by unfold z; field_simp; ring,
      Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      mul_comm ε,← div_le_iff₀ hε]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  refine ⟨2-z,by linarith,?_⟩
  filter_upwards [hl,eventually_ge_atTop t₀,hs.grow.eventually_ge_atTop 1]
    with t hgrid ht hb a ha y J hJ Ω _ P _ N hn
  obtain ⟨c,hc⟩ := hgrid y
  let E (j : Fin l) := {ω | Trial v a (a+t) (-((2-z)*S.B t)) J
    (siteWindow (c j) (d*S.W t)) (sample N ω)}
  refine (measureReal_mono (s₂ := ⋃ j, E j) ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le E).trans ?_)
  · rintro ω ⟨p,hp⟩
    obtain ⟨j,hj⟩ := hc _ (hJ (start_mem hp.1.1 hp.2))
    exact mem_iUnion.mpr ⟨j,p,hp,hj⟩
  · refine (Finset.sum_le_sum (fun j _ => htail t ht a ha (c j) Ω P N hn J _ z
      (by linarith only [hb] : -((2-z)*S.B t)+2 ≤ z*S.B t))).trans ?_
    simpa using hsmall

end TetrominoDeposition.Sh.PanelBands
