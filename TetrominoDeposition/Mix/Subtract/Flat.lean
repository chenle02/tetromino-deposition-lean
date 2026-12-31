/-
Le Chen. The mixed moment of the flat profile at a finite age, with
constants common to all fractions, from E:mix-39 (Chapter 19).
-/
module

public import TetrominoDeposition.Mix.Subtract.Price
public import TetrominoDeposition.Mix.Subtract.Age
public import TetrominoDeposition.Mix.ProfileTarget
public import TetrominoDeposition.Gaussian.FlatMixedClosure
public import TetrominoDeposition.Gaussian.MixedTransferClosure
public import TetrominoDeposition.Exchange.PriceIdentitiesParam.Closure
import TetrominoDeposition.Cell.SpatialOscillationClosure
import TetrominoDeposition.Mix.EarlyMomentsClosure
import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory

namespace TetrominoDeposition.Mix.Subtract

open Ages (Diagram)
open Exchange
open Gaussian (offered)
open Graphical (Profile)
open Gaussian.FlatSide (experiment)
open Gaussian.FlatProof
open Cell (SpatialMoments)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The flat scores at the sticky age r, as a profile. -/
def flatAt (r : ℝ) (ω : S) : Profile ℝ := fun i => X.score 0 r 0 i ω

lemma flat_ae (r : ℝ) (i : ℤ) : AEMeasurable (fun ω => flatAt X r ω i) X.law :=
  score_ae X r i

/-- The oscillation bounds give the moments of the increments. -/
lemma flat_moments {O : ℕ → ℝ} {r : ℝ}
    (h : ∀ (q m : ℕ) (y : ℤ), 1 ≤ q → 1 ≤ m →
      Integrable (fun ω => Gaussian.oscillation m y (flatAt X r ω) ^ q) X.law ∧
        ∫ ω, Gaussian.oscillation m y (flatAt X r ω) ^ q ∂X.law ≤ O q * (m:ℝ) ^ ((q:ℝ) / 2)) :
    SpatialMoments X.law (flatAt X r) O := by
  intro p hp y m hm
  obtain ⟨i, b⟩ := h p m y (by omega) hm
  have ae := (flat_ae X r (y + m)).sub (flat_ae X r y)
  have le (ω : S) : |flatAt X r ω (y + m) - flatAt X r ω y| ^ (p:ℝ) ≤
      Gaussian.oscillation m y (flatAt X r ω) ^ p := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (Cell.SpatialOscillation.inside _ (by omega) (by omega)) p
  have j : Integrable (fun ω => |flatAt X r ω (y + m) - flatAt X r ω y| ^ (p:ℝ)) X.law := by
    refine i.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((continuous_abs.measurable.comp_aemeasurable ae).pow_const (p:ℝ)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact le ω
  refine ⟨ae, j, (integral_mono j i le).trans (b.trans_eq ?_)⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 2; ring

/-- The flat scores have a law that does not change under a shift of the sites. -/
lemma flat_shift (r : ℝ) (t : ℤ) :
    IdentDistrib (fun ω a => flatAt X r ω (a + t)) (fun ω a => flatAt X r ω a) X.law X.law := by
  have h := (profile_shift_ident X.clocks (X.physical r) t).comp
    (u := fun (Y : Profile ℝ) a => X.d * Y a - X.drift * r) (by fun_prop)
  have e (ω : S) (a : ℤ) : flatAt X r ω a = X.d * Cell.scoreFromZero X.N (Cell.marks ∘ X.B)
      .output 0 a (X.physical r) ω - X.drift * r := by
    simp only [flatAt, score_zero, zero_div]
  simp only [e]
  exact h

/-- The table of the sticky price weights. Its offers are in sticky units. -/
def table (hor : ℕ → ℝ) (good : Set S) : Ordered.Table := fun n _ _ l =>
  ⟨priceTotal X hor good n ⟨l.size, l.nonempty, l.site, fun i => l.offer i / X.d, l.j⟩, 0, 0, 0⟩

lemma allowed_le {l : Ordered.Offers} {n W g g' : ℝ} (hn : 1 ≤ n) (hW : 0 ≤ W) (hg : g ≤ g')
    (h : l.allowed n W g) : l.allowed n W g' := by
  refine ⟨h.1, fun i => ⟨(h.2 i).1, le_trans ?_ (h.2 i).2.1, (h.2 i).2.2.trans ?_⟩⟩
  · have := Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hg)
    nlinarith
  · have := Real.rpow_le_rpow_of_exponent_le hn hg
    nlinarith

/-- The square identity for the table, at the profile of the flat scores. -/
lemma table_square {hor : ℕ → ℝ} (h0 : ∀ n, 0 ≤ hor n) {good : Set S}
    (hG : GoodSetP X.law X.N X.B hor good) (n : ℕ) {r : ℝ} (hr : X.α * hor n = r) (N ρ : ℝ)
    (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) (hs : ∀ i ∈ A, i ≤ 0)
    (hm : A.max' hA = 0) (hj : 0 < j) :
    (table X hor good n N ρ (experiment A hA f j)).x =
      (1/2 : ℝ) * ((∫ ω, (offered A hA f (flatAt X r ω) - flatAt X r ω (j+1)) ^ 2 ∂X.law) -
        ∫ ω, (offered A hA f (flatAt X r ω) - flatAt X r ω j) ^ 2 ∂X.law) := by
  subst hr
  exact square X priceIdentitiesParam.{v} h0 hG n A hA f j hs hm hj

/-- Two values of the table at allowed lists are close, by E:mix-39 at one size. -/
lemma table_diff {ζ a e b Ce Cl Cm : ℝ} (hCe : 0 < Ce) (hCl : 0 < Cl) (hCm : 0 < Cm)
    {good : Set S} (hG : GoodSetP X.law X.N X.B (stickyHor X ζ) good) {u : ℕ} {W : ℝ}
    (hu : (1:ℝ) ≤ u) (hW : 0 ≤ W)
    (H : ∀ l h : Ordered.Offers, l.allowed u W a → h.allowed u W a →
      let x := priceTotal X (stickyHor X ζ) good u
      let y := meetTotal X (stickyHor X ζ) good u
      |x l * y h - y l * x h| ≤ Ce * (u:ℝ) ^ (-e) ∧
        y l ≤ 1 ∧ 1 - y l ≤ Cl * (u:ℝ) ^ (-b) ∧ x l ≤ Cm * (u:ℝ) ^ (b / 2))
    {g : ℝ} (hg : g ≤ a) {N ρ : ℝ} {l h : Ordered.Offers} (hl : l.allowed u W g)
    (hh : h.allowed u W g) :
    |(table X (stickyHor X ζ) good u N ρ l).x - (table X (stickyHor X ζ) good u N ρ h).x| ≤
      (Ce + 2 * (Cm * Cl)) * (u:ℝ) ^ (-min e (b/2)) := by
  have u0 : (0:ℝ) < u := zero_lt_one.trans_le hu
  have hor0 (n : ℕ) : 0 ≤ stickyHor X ζ n :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) X.pos.le
  change |priceTotal X (stickyHor X ζ) good u _ - priceTotal X (stickyHor X ζ) good u _| ≤ _
  generalize e1 : (⟨l.size, l.nonempty, l.site, fun i => l.offer i / X.d, l.j⟩ :
    Ordered.Offers) = l'
  generalize e2 : (⟨h.size, h.nonempty, h.site, fun i => h.offer i / X.d, h.j⟩ :
    Ordered.Offers) = h'
  have hl : l'.allowed u W a := by subst e1; exact allowed_le hu hW hg hl
  have hh : h'.allowed u W a := by subst e2; exact allowed_le hu hW hg hh
  obtain ⟨d1, y1, z1, x1⟩ := H l' h' hl hh
  obtain ⟨-, y2, z2, x2⟩ := H h' l' hh hl
  have w := weight_diff (price_nonneg X priceIdentitiesParam.{v} hor0 hG u l')
    (price_nonneg X priceIdentitiesParam.{v} hor0 hG u h') d1 y1 y2 z1 z2 x1 x2
  have pw : (u:ℝ) ^ (b/2) * (u:ℝ) ^ (-b) = (u:ℝ) ^ (-(b/2)) := by
    rw [← Real.rpow_add u0]; congr 1; ring
  have p1 : (u:ℝ) ^ (-e) ≤ (u:ℝ) ^ (-min e (b/2)) :=
    Real.rpow_le_rpow_of_exponent_le hu (neg_le_neg (min_le_left _ _))
  have p2 : (u:ℝ) ^ (-(b/2)) ≤ (u:ℝ) ^ (-min e (b/2)) :=
    Real.rpow_le_rpow_of_exponent_le hu (neg_le_neg (min_le_right _ _))
  refine w.trans ?_
  calc Ce * (u:ℝ) ^ (-e) + 2 * (Cm * (u:ℝ) ^ (b/2) * (Cl * (u:ℝ) ^ (-b)))
      = Ce * (u:ℝ) ^ (-e) + 2 * (Cm * Cl) * (u:ℝ) ^ (-(b/2)) := by rw [← pw]; ring
    _ ≤ Ce * (u:ℝ) ^ (-min e (b/2)) + 2 * (Cm * Cl) * (u:ℝ) ^ (-min e (b/2)) := by gcongr
    _ = _ := by ring

/-- Good clock sets exist for every horizon function. -/
lemma good_exists (hor : ℕ → ℝ) : ∃ good : Set S, GoodSetP X.law X.N X.B hor good := by
  have hc : Graphical.Clocks X.law X.N := X.clocks.1
  have q (a : ℤ) (t : Graphical.Time) : ∀ᵐ ω ∂X.law, ¬ Graphical.ring (X.N ω) a t :=
    Cell.quiet_at X.clocks.1 a t
  let G : Set S := {ω | Graphical.good (X.N ω) ∧
    (∀ (a : ℤ) (q : ℚ), ¬ Graphical.ring (X.N ω) a (Real.toNNReal (q : ℝ))) ∧
    (∀ a : ℤ, ¬ Graphical.ring (X.N ω) a 0) ∧
    ∀ (a : ℤ) (m : ℕ) (q : ℚ), ¬ Graphical.ring (X.N ω) a (Real.toNNReal (hor m - (q : ℝ)))}
  have hG : ∀ᵐ ω ∂X.law, ω ∈ G := by
    filter_upwards [(Graphical.depth_and_good hc).2,
      ae_all_iff.2 fun a => ae_all_iff.2 fun r : ℚ => q a (Real.toNNReal (r : ℝ)),
      ae_all_iff.2 fun a => q a 0,
      ae_all_iff.2 fun a => ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun r : ℚ =>
        q a (Real.toNNReal (hor m - (r : ℝ)))] with ω h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨D, hd, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.1 hG)
  have sub : ∀ ω ∈ Dᶜ, ω ∈ G := fun ω h => by_contra fun k => h (hd k)
  exact ⟨Dᶜ, hm.compl, by rw [ae_iff]; simpa using hz, fun ω h => (sub ω h).1,
    fun ω h => (sub ω h).2.1, fun ω h => (sub ω h).2.2.1, fun ω h => (sub ω h).2.2.2⟩

/-- **E:mix-39 for the flat profile.** For every large m there is an age u ≥ m, with scale A_u and
m ≤ A_u², at which every normalized mixed moment on [-m, m] is at most C m^(1-β). -/
theorem flat_bound (hs : UniformScale.{v}) (hr : UniformScaleRatio.{v})
    (ho : UniformFlatOscillation.{v}) (hw : UniformWeights.{v}) :
    ∃ (ζ β C : ℝ) (m₀ : ℕ), 0 < ζ ∧ 0 < β ∧ β ≤ 1/4 ∧ 0 < C ∧ 1 ≤ m₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ), m₀ ≤ m →
        ∃ (u : ℕ) (A : ℝ), m₀ ≤ u ∧ m ≤ u ∧ IsScale X u A ∧ (m:ℝ) ≤ A ^ 2 ∧
          ∀ T : Gaussian.Transfer.Test m,
            |∫ ω, T.prod (flatAt X ((u:ℝ) ^ (1+ζ)) ω) ∂X.law| ≤ C * (m:ℝ) ^ (1-β) := by
  obtain ⟨O, hO⟩ := ho
  obtain ⟨ζ, a, e, b, Ce, Cl, Cm, n₀, hζ, ha, he, hb, hCe, hCl, hCm, hn₀, H⟩ := hw
  obtain ⟨Co, hCo, hosc⟩ := Cell.spatialOscillation.{v}.1 O 2 (by norm_num)
  have two (x : ℝ) : x ^ (2:ℝ) = x ^ 2 := by norm_num
  have hosq : OscSq.{v} O Co := by
    constructor
    · intro Ω _ P _ prof hsp n y hn
      simpa only [two, sq_abs] using (hosc Ω P prof hsp n hn y).2.1
    · intro Ω _ P _ prof hsp n y hn
      simpa only [two, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] using
        (hosc Ω P prof hsp n hn y).2.2
  obtain ⟨M, hM, age⟩ := exists_age hs hr n₀
  let g : ℝ := min a (1/2)
  have hg : 0 < g := lt_min ha (by norm_num)
  have hg2 : g ≤ 1/2 := min_le_right _ _
  let κ : ℝ := min e (b/2)
  have hκ : 0 < κ := lt_min he (by linarith)
  let D : ℝ := Ce + 2 * (Cm * Cl)
  have hD : 0 < D := by positivity
  refine ⟨ζ, min κ (g/2), D + Co * (1+3), M, hζ, lt_min hκ (by linarith),
    (min_le_right _ _).trans (by linarith), by positivity, hM, ?_⟩
  intro S _ X m hm
  obtain ⟨u, A, un, um, hA, A1, A2⟩ := age S X (2*m) (by omega)
  have m1 : 1 ≤ m := hM.trans hm
  have mR : (1:ℝ) ≤ m := by exact_mod_cast m1
  have m0 : (0:ℝ) < m := zero_lt_one.trans_le mR
  push_cast at A1 A2
  have muR : (m:ℝ) ≤ u := by exact_mod_cast (by omega : m ≤ u)
  have uR : (1:ℝ) ≤ u := mR.trans muR
  have u0 : (0:ℝ) < u := zero_lt_one.trans_le uR
  refine ⟨u, A, by omega, by omega, hA, by linarith, fun T => ?_⟩
  obtain ⟨good, hG⟩ := good_exists X (stickyHor X ζ)
  have hα := X.pos
  have hor0 (n : ℕ) : 0 ≤ stickyHor X ζ n :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hα.le
  have rr : (X.α:ℝ) * stickyHor X ζ u = (u:ℝ) ^ (1+ζ) := by
    unfold stickyHor; field_simp
  set r : ℝ := (u:ℝ) ^ (1+ζ) with hrdef
  have r0 : 0 ≤ r := Real.rpow_nonneg u0.le _
  set prof : S → Profile ℝ := flatAt X r with hprof
  have hsp : SpatialMoments X.law prof O := flat_moments X fun q n y => hO S X r r0 q n y
  have hae := flat_ae X r
  obtain ⟨k, hk1, hkm, I, hI, hsub, f, hf⟩ := T
  have hDQ := all_diff_sq_int hosq X.law hsp hae
  have hSQ : ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ (f : ℤ → ℝ), A.sup' hA f = 0 → ∀ (c : ℤ),
        Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) X.law :=
    fun A hA hs f hf => all_offered_cut_sq_int hosq X.law hsp hae hA f m1 hs hf
  set t : ℤ := I.max' hI with ht
  obtain ⟨sub', max'⟩ := shifted_list_subset_and_max hI hsub
  have t0 : t ≤ 0 := (Finset.mem_Icc.1 (hsub (I.max'_mem hI))).2
  have t1 : -(m:ℤ) ≤ t := (Finset.mem_Icc.1 (hsub (I.max'_mem hI))).1
  have f' := offered_sup'_shift_zero I hI f t hf
  set L : ℝ := (u:ℝ) ^ (-g) * A ^ 2 / 4 with hL
  have L0 : 0 ≤ L := by positivity
  set g₀ : ℕ := max 1 ⌈L⌉₊ with hg₀
  have g1 : 1 ≤ g₀ := le_max_left _ _
  have gL : L ≤ g₀ := (Nat.le_ceil L).trans (by exact_mod_cast le_max_right _ _)
  have LK : L ≤ (m:ℝ) ^ (1-g) := by
    have p : (u:ℝ) ^ (-g) ≤ (m:ℝ) ^ (-g) := Real.rpow_le_rpow_of_nonpos m0 muR (by linarith)
    have q := rpow_neg_mul_self (η := g) m0
    have p0 : 0 ≤ (m:ℝ) ^ (-g) := by positivity
    have : (u:ℝ) ^ (-g) * A ^ 2 ≤ (m:ℝ) ^ (-g) * (2 * (2 * m)) :=
      mul_le_mul p A2 (sq_nonneg A) p0
    rw [hL, ← q]; linarith
  have gK : (g₀:ℝ) ≤ 3 * (m:ℝ) ^ (1-g) := by
    have one : (1:ℝ) ≤ (m:ℝ) ^ (1-g) := Real.one_le_rpow mR (by linarith)
    have c := (Nat.ceil_lt_add_one L0).le
    rw [hg₀, Nat.cast_max]
    exact max_le (by push_cast; linarith) (by linarith)
  have pair {j : ℕ} (hj : j ∈ Finset.Ico g₀ k) := allowed_pair (W := fun _ => A ^ 2) (f := f)
    (g := g) (n_idx := u) (by omega) (by omega) hg (by simpa using (by linarith : (m:ℝ) ≤ A ^ 2))
    hI hsub sub' max' t0 t1 g1 gL hkm hj
  obtain ⟨It, hIt⟩ : ∃ It, It = table X (stickyHor X ζ) good := ⟨_, rfl⟩
  have hl_eq : ∀ j ∈ Finset.Ico g₀ k,
      (It u 0 0 (experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) ((j : ℤ) - t))).x =
      ∫ ω, (1 / 2 : ℝ) * ((offered I hI f (prof ω) - prof ω ((j : ℤ) + 1)) ^ 2 -
        (offered I hI f (prof ω) - prof ω (j : ℤ)) ^ 2) ∂X.law := by
    intro j hj
    have := (Finset.mem_Ico.1 hj).1
    exact left_price_translated X.law hae hSQ hI sub' f' hsub hf (j := (j : ℤ))
      (j' := (j : ℤ) - t) (t := t) rfl (by
        rw [hIt]
        exact table_square X hor0 hG u rr 0 0 _ _ _ _ (fun i hi => (Finset.mem_Icc.1 (sub' hi)).2)
          max' (by omega)) (flat_shift X r t)
  have hr_eq : ∀ j ∈ Finset.Ico g₀ k,
      (It u 0 0 (experiment {0} (Finset.singleton_nonempty 0) (fun _ => 0) (j : ℤ))).x =
      ∫ ω, (1 / 2 : ℝ) * ((prof ω 0 - prof ω ((j : ℤ) + 1)) ^ 2 -
        (prof ω 0 - prof ω (j : ℤ)) ^ 2) ∂X.law := by
    intro j hj
    have := (Finset.mem_Ico.1 hj).1
    exact reference_price_integral X.law hDQ (j := (j : ℤ))
      (by rw [hIt]; exact table_square X hor0 hG u rr 0 0 _ _ _ _ (by simp) (by simp) (by omega))
  have diff (l h : Ordered.Offers) (hl : l.allowed u (A ^ 2) g) (hh : h.allowed u (A ^ 2) g) :
      |(It u 0 0 l).x - (It u 0 0 h).x| ≤ D * (u:ℝ) ^ (-κ) := by
    rw [hIt]
    exact table_diff X hCe hCl hCm hG uR (sq_nonneg A) (H S X good hG u A un hA)
      (min_le_left _ _) hl hh
  have hη : g/2 + (1-g) = 1 - g/2 := by ring
  change |∫ ω, (offered I hI f (prof ω) - prof ω 0) * (prof ω k - prof ω 0) ∂X.law| ≤ _
  rcases le_total g₀ k with hgk | hgk
  · have G := gap_abs_le X.law hosq hCo hsp hae hSQ hDQ hI hgk g1 hkm hsub hf m1
      (by linarith : 0 < 1-g) (by linarith : 0 < g/2) hη (by norm_num) gK
      (Bsum := D * (u:ℝ) ^ (-κ)) (It := It) (ρ := 0) (Nreal := 0) (n := u) (by positivity)
      (fun j hj => diff _ _ (pair hj).2.2.1 (pair hj).2.2.2) hl_eq hr_eq
    refine G.trans (le_trans (add_le_add_left ?_ _) (pow_exponents_le mR hD.le
      (by positivity : 0 ≤ Co * (1+3)) (min_le_left κ (g/2)) (min_le_right κ (g/2))))
    have p : (u:ℝ) ^ (-κ) ≤ (m:ℝ) ^ (-κ) := Real.rpow_le_rpow_of_nonpos m0 muR (by linarith)
    calc (m:ℝ) * (D * (u:ℝ) ^ (-κ)) ≤ m * (D * (m:ℝ) ^ (-κ)) := by gcongr
      _ = D * ((m:ℝ) ^ (-κ) * m) := by ring
      _ = D * (m:ℝ) ^ (1-κ) := by rw [rpow_neg_mul_self m0]
  · exact (amgm_cut_bound X.law hosq hCo hsp hae hI hsub hf m1 g1 (by linarith : 0 < 1-g)
      (by linarith : 0 < g/2) hη (by norm_num) gK (x := (k:ℤ)) (by omega) (by omega)).trans
        (pow_single_le mR hD.le (by positivity : 0 ≤ Co * (1+3)) (min_le_left κ (g/2))
          (min_le_right κ (g/2)))

end TetrominoDeposition.Mix.Subtract
