/-
Le Chen. L:mix-exchange from its two parts, the list of radii and the
cuts, with the matching of D10 and the shell tests. All constants come before the fraction.
Book, Chapter 19. After `Exchange/Radii/Assembly`.
-/
module

public import TetrominoDeposition.Mix.Realize.Matched
public import TetrominoDeposition.Mix.Realize.Weigh
public import TetrominoDeposition.Mix.Determinant.Bulk
public import TetrominoDeposition.Exchange.Radii.Assembly
public import TetrominoDeposition.Exchange.Radii.Meet
public import TetrominoDeposition.Exchange.OptionsScales

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange
open Exchange.Radii hiding radius
open Shells
open Shells.Variables (Band radius side)
open Cell (AxisZ RecordZ Copies Horizon Tag)
open Exchange.Match (hole windows Bounds)

/-- The constants of E:mix-43 may be used from any later age on. -/
lemma ratio_from {a b R t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (H : PowerRatioWith.{0} a b R t₀) :
    PowerRatioWith.{0} a b R t₁ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  exact ⟨h1, h2, h3, h4, h5.trans h, fun S _ X r t A B hr => h6 S X r t A B (h.trans hr)⟩

lemma small_more {S : Type*} [MeasurableSpace S] {X : Diagram S} {ζ ρ K K' c : ℝ} {n : ℕ}
    {bad : Set (Cut × S)} (h : K ≤ K') (H : SmallBad X ζ ρ K c n bad) :
    SmallBad X ζ ρ K' c n bad := by
  obtain ⟨h1, E, h2, h3, h4⟩ := H
  have p (x : ℝ) : 0 ≤ (n:ℝ) ^ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨h1, E, h2, h3.trans (mul_le_mul_of_nonneg_right h (p _)),
    h4.mono fun o ho => ho.trans (mul_le_mul_of_nonneg_right h (p _))⟩

/-- The good set is fine at the horizon of the size n. -/
lemma sticky_fine {X : Diagram Clock} (Rd : Reads X.α X.law X.N X.B) {ζ : ℝ} {good : Set Clock}
    (h : GoodSetP X.law X.N X.B (stickyHor X ζ) good) (n : ℕ) :
    Fine X.N X.B (stickyHor X ζ n) good where
  counts := Rd.clocks.1.1
  bits := Rd.clocks.2.1
  meas := h.1
  clean := h.2.2.1
  start := h.2.2.2.2.1
  stop Y hY i := by simpa using h.2.2.2.2.2 Y hY i n 0

/-- From one size on the normalized bulk is a probability law, at every fraction. -/
lemma bulk_law {ρ ζ : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) (hζ2 : ζ ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Diagram Clock, IsProbabilityMeasure (stickyBulkLaw X ζ ρ n) := by
  have h1 := ((tendsto_rpow_atTop (show 0 < ζ + ρ/8 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 2
  filter_upwards [h1, eventually_ge_atTop 1] with n h2 hn X
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : (n:ℝ) ^ (1-ρ/8) < (n:ℝ) ^ (1+ζ) / 2 := by
    have e : (n:ℝ) ^ (1+ζ) = (n:ℝ) ^ (1-ρ/8) * (n:ℝ) ^ (ζ+ρ/8) := by
      rw [← Real.rpow_add n0]; ring_nf
    have h4 : 0 < (n:ℝ) ^ (1-ρ/8) := Real.rpow_pos_of_pos n0 _
    have h5 : 2 < (n:ℝ) ^ (ζ+ρ/8) := h2
    rw [e]
    nlinarith
  exact normal_prob (Determinant.sticky_bulk_pos X ζ ρ hn h3)
    ((Determinant.sticky_bulk_upper X hζ2 ρ hn).trans_lt ENNReal.ofReal_lt_top).ne

/-- L:mix-exchange from the list part and the cut part. -/
theorem radii_of_parts (lists : AgeListSupply) (cutsPart : AgeChoiceSupply) :
    UniformRadiiSupply := by
  classical
  intro hsc hopt hmeet hmat htest a b R t₂ hP
  obtain ⟨t₁, ht1, HT⟩ := htest
  let t₀ := max t₂ t₁
  have ht0 : 1 ≤ t₀ := ht1.trans (le_max_right _ _)
  obtain ⟨ρ₀, r0, r1, HC⟩ := cutsPart hsc hopt hmeet a b R t₀ (ratio_from (le_max_left _ _) hP)
  refine ⟨ρ₀, r0, r1, fun ρ ζ ε hζ hζρ hρ' he he1 => ?_⟩
  have hρ : 0 < ρ := hζ.trans_le hζρ
  have hρ2 : ρ < 1/2 := hρ'.trans_lt r1
  -- the shell tests and their constants
  obtain ⟨F, κ, Z, m₀, E, m₁, -, hκ, hZ, -, HX⟩ := HT (1-ρ/2) (1-ρ/4) 6 (1/100) 20 (by linarith)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  -- D, then ξ, w, ξ' and the constants of the discarded sets
  obtain ⟨D₀, D₁, d0, d1, HD⟩ := hmat E
  let Λ : ℝ := E.C * (1+1+1)^E.k
  have hΛ : 0 < Λ := mul_pos (zero_lt_one.trans_le E.one) (by positivity)
  let D : ℝ := max D₁ (2*Λ+1)
  have hDΛ : 2*Λ < D := (lt_add_one _).trans_le (le_max_right _ _)
  have hD1 : 1 ≤ D := (d0.trans d1).trans (le_max_left _ _)
  obtain ⟨ξ, hξ, hξ1, Hξ⟩ := HC ρ ζ hζ hζρ hρ' D₀ d0
  obtain ⟨w, w0, w1, Hw⟩ := HD D (le_max_left _ _) ξ hξ hξ1
  obtain ⟨ξ', K, c₀, hξ', hξξ, hK, hc₀, Hbad⟩ := Hξ w w0
  obtain ⟨Φ', h₀, hΦ', h00, h01, Hh⟩ := Hw ξ' hξ' hξξ
  -- the tests, with the triple of the visit, and h dyadic
  let Φ : Finset (ℝ × ℝ × ℝ) := insert (1,1,w/2) Φ'
  have hΦ : ∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2 := by
    intro φ hφ
    rcases Finset.mem_insert.1 hφ with rfl | hφ
    · exact ⟨le_rfl, le_rfl, half_pos w0⟩
    · exact hΦ' φ hφ
  obtain ⟨h₁, h10, hδ⟩ : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ φ ∈ Φ, h₁ ≤ E.δ φ.1 φ.2.1 φ.2.2 := by
    obtain ⟨ψ, p1, p2⟩ := Φ.exists_min_image (fun φ => E.δ φ.1 φ.2.1 φ.2.2)
      ⟨_, Finset.mem_insert_self _ _⟩
    exact ⟨_, E.pos _ _ _ (hΦ ψ p1).1 (hΦ ψ p1).2.1 (hΦ ψ p1).2.2, p2⟩
  let δ : ℝ := E.δ 1 1 (w/2)
  have hδ0 : 0 < δ := E.pos 1 1 (w/2) le_rfl le_rfl (half_pos w0)
  obtain ⟨e₀, he₀⟩ := exists_pow_lt_of_lt_one (lt_min h00 h10) (by norm_num : (1/2 : ℝ) < 1)
  let e : ℕ := e₀ + 2
  let h : ℝ := 1/2^e
  have hh0 : 0 < h := by positivity
  have hh : h ≤ (1/2 : ℝ)^e₀ := by
    have : h = (1/2 : ℝ)^e := by simp [h]
    rw [this]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  have hhh₀ : h ≤ h₀ := (hh.trans he₀.le).trans (min_le_left _ _)
  have hhh₁ : h ≤ h₁ := (hh.trans he₀.le).trans (min_le_right _ _)
  have hhδ : h ≤ δ := hhh₁.trans (hδ (1,1,w/2) (Finset.mem_insert_self _ _))
  have hh2 : h < 1/2 := by linarith
  -- the slack t, the change and its constants, the distance of the guard
  obtain ⟨t, ht, Ht⟩ := Hh h hh0 hhh₀
  obtain ⟨q₀, M, r₀, hq, hM, -, HR⟩ := Ht (ε^200) (by positivity)
    (pow_lt_one₀ he.le he1 (by norm_num))
  obtain ⟨b₁, hb1, Hb⟩ := lists F κ Z hκ hZ e M (q₀/2) ε (by omega) hM (half_pos hq) he
  obtain ⟨m₂, Hm₂⟩ := Hbad D h t Λ δ hδ0 hh0 hhδ (by linarith) ht hΛ hDΛ
  -- the first size
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have big (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) ^ (1-ρ/2) :=
    ((tendsto_rpow_atTop (by linarith)).comp hcast).eventually_ge_atTop x
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((big r₀).and ((big (radius (e+1))).and ((big t₀).and
    ((hcast.eventually_ge_atTop m₀).and ((hcast.eventually_ge_atTop (m₁ Φ h)).and
    ((eventually_ge_atTop m₂).and ((hcast.eventually_ge_atTop t₀).and
      (bulk_law hρ hζ (by linarith)))))))))
  refine ⟨M+1, q₀/2, max K 1, c₀, b₁, max n₀ 1, by linarith, half_pos hq,
    zero_lt_one.trans_le (le_max_right _ _), hc₀, hb1, le_max_right _ _, ?_⟩
  intro X Rd good hgood n B hn hB
  have := X.prob
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have n9 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n9
  have := n8 X
  -- the scale at all ages, and the readers
  obtain ⟨⟨A, hA1⟩, HU⟩ := HX Clock X
  have hA : ScaleFrom X t₀ A := fun s hs => hA1 s ((le_max_right _ _).trans hs)
  have eA : A n = B := le_antisymm (scale_mono (by linarith) le_rfl (hA n n7) hB)
    (scale_mono (by linarith) le_rfl hB (hA n n7))
  subst eA
  obtain ⟨U, hU, hfr, hrare, hpath⟩ := HU A hA1 D hD1
  obtain ⟨C, hC, hm, HA⟩ := operations_at Rd
  obtain ⟨bad, hbad, Hch⟩ := Hm₂ X Rd good hgood A hA C hC n n6
  refine ⟨bad, fun l hl => small_more (le_max_left _ _) (hbad l hl), fun l₀ l₁ al₀ al₁ => ?_⟩
  let l : Bool → Ordered.Offers := fun k => if k then l₁ else l₀
  have ch := Hch l (by intro k; cases k; exacts [al₀, al₁])
  have lev (i : Fin (Ordered.dyadicCount n ρ)) : (n:ℝ) ^ (1-ρ/2) ≤ radius (level ρ n i) :=
    (radius_range (by linarith) hn1 (level_mem i)).1
  have hle (i : Fin (Ordered.dyadicCount n ρ)) : e + 1 ≤ level ρ n i := by
    have := n2.trans (lev i)
    unfold Shells.Variables.radius at this
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 this
  have hlt (i : Fin (Ordered.dyadicCount n ρ)) : t₀ ≤ radius (level ρ n i) := n3.trans (lev i)
  have hr (i : Fin (Ordered.dyadicCount n ρ)) : 0 < ageRadius X (level ρ n i) := ageRadius_pos _
  let H : ℝ := stickyHor X ζ n
  obtain ⟨G, swap, fill, op, laws⟩ := HA H
  have law := laws (stickyBulkLaw X ζ ρ n)
  have hF : Fine X.N X.B H good := sticky_fine Rd hgood n
  let L : ℝ := cutSlack X n
  have hL : 0 < L := cutSlack_pos n9
  -- the matching at every radius, on one space of randomness
  choose V₁ mV θ₁ pθ pts₁ c₁ g HL₁ using fun i => level_match (L := L) (n := n) Rd hL (ch.slack i)
    (HR Clock X _ _ (n1.trans (lev i)) (hA _ (hlt i)))
  let θ : Measure (∀ i, V₁ i) := Measure.pi θ₁
  have HL (i : Fin (Ordered.dyadicCount n ρ)) :=
    (HL₁ i).drawn (measurePreserving_eval θ₁ i : MeasurePreserving (eval i) θ (θ₁ i))
  let pts i := Exchange.Radii.drawn (eval i) (pts₁ i)
  let c i := Exchange.Radii.drawn (eval i) (c₁ i)
  -- the shell events, inside the firm points
  let V : Shells.Variables.Scales := ageScales X A
  let K₀ : Set Pairs := {z | ∀ i, Firm C H X.N X.B l good G
    (windows V (ageRadius X (level ρ n i)) D h w) X.law swap fill
    (hole V (ageRadius X (level ρ n i)) D h) (hole V (ageRadius X (level ρ n i)) D 1) z}
  have hK₀ : ∀ᵐ z ∂Ordered.jointLaw (stickyBulkLaw X ζ ρ n) X.law, z ∈ K₀ := by
    refine ae_all_iff.2 fun i => firm_ae Rd hF hgood.2.1 hC hm op law
      (hole_small (hr i).le (by linarith)) rfl (mul_pos hh0 (hr i)).le fun j => ?_
    unfold hole
    split_ifs
    · exact le_rfl
    · exact zero_le
  let wt := pairWeights X ζ good bad n l
  obtain ⟨K₁, hKs, hKm, hKa, HLS⟩ := Hb X Rd C hC hm A t₁ D U hA1 hD1 hU hrare ρ n n9 hle
    (fun i => (le_max_right _ _).trans (hlt i)) E Φ
    (hpath.mono fun x hx i hi J hJ k => hx Φ hΦ h hh0 (fun φ hφ => hhh₁.trans (hδ φ hφ)) n n5 _
      (level_mem i) hi J hJ k)
    H l good G swap fill (stickyBulkLaw X ζ ρ n) hF op law wt w L (∀ i, V₁ i) θ pts c
    (fun i => (HL i).adds) (fun i => (HL i).law) ((n:ℝ) ^ (-20 : ℝ)) (hfr n n4) K₀ hK₀
  let V' := keptPairs X ζ ρ good bad n l
  have hcut : ∀ x ∈ V', ∀ k, 0 < (cutAt x k).1 ∧ (cutAt x k).1 < H := by
    intro x hx k
    obtain ⟨c1, c2, -⟩ := (hx k).1
    have c3 : (0:ℝ) < (n:ℝ) ^ (1-ρ/8) := Real.rpow_pos_of_pos (by linarith) _
    have hα := X.pos
    change (n:ℝ) ^ (1-ρ/8) ≤ X.α * (cutAt x k).1 at c1
    change X.α * (cutAt x k).1 ≤ (n:ℝ) ^ (1+ζ) / 2 at c2
    constructor
    · exact (mul_pos_iff_of_pos_left hα).1 (c3.trans_le c1)
    · refine (lt_div_iff₀' hα).2 ?_
      linarith
  obtain ⟨N₀, HN⟩ := age_matching (l := l) (wt := wt) (b := b₁) (κ := κ) (Z := Z) (V := V')
    (q := q₀/2) Rd hC hm hF hgood.2.1 op law hU hh0 hh2 (Finset.subset_insert (1,1,w/2) Φ') hM.le
    (fun i => by simpa only [mul_div_cancel₀ q₀ (two_ne_zero' ℝ)] using HL i) hKm hKa hcut
    fun x hx i k => ch.original x hx i k
  let ex i := missed hC H (g i) (N₀ i)
  let un (k : Bool) (i : Fin (Ordered.dyadicCount n ρ)) :=
    unmetAt X C H l A D₀ ξ ξ' w k (level ρ n i)
  let ready i := {x | x ∉ ex i ∧ x ∉ un false i ∧ x ∉ un true i}
  let p := agePatch X hC H l good G swap fill wt A D h w L U κ Z E Φ ρ n b₁ c K₁ V' ready
  let T : Ordered.Tests Pairs (Ordered.dyadicCount n ρ) :=
    { V := V', shell := fun i => (p i).Eᶜ, extra := ex
      guard := fun i => ((p i).d.guardTest θ (q₀/2))ᶜ, left := un false, right := un true }
  obtain ⟨loc, sh⟩ := HLS ready T ch.regular (fun _ => rfl) fun _ => rfl
  refine ⟨(n:ℝ) ^ (-20 : ℝ), by positivity,
    le_mul_of_one_le_left (by positivity) (le_max_right _ _), Clock × Clock, ∀ i, V₁ i,
    Option Signature, inferInstance, inferInstance, X.law.prod X.law, θ, inferInstance,
    inferInstance, T, p, ?_⟩
  refine ⟨ch.support, loc, sh, fun i => ?_, ⟨fun x hx i => hx, fun x hx i hxE k => ?_⟩,
    ⟨fun x hx => ch.meetings x hx false, fun x hx => ch.meetings x hx true⟩,
    HN ready T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => Iff.rfl⟩
  · exact age_windows hC hF op law n9 (hr i) hh0 (by linarith)
      (mul_nonneg (by linarith) (width_nonneg _))
  · have hfirm := (hKs hxE.1.2).1 i
    have hk := hfirm.2.1 k k
    simp only [arrange, ite_true] at hk
    have hadm : (systemAt C H X.N X.B l x k).Admissible :=
      ready_admissible hF hC op ⟨hfirm.1, hk, hcut x hx k⟩
    have hpaths := sh.paths i x hxE
    obtain ⟨v1, v2⟩ := ch.visit x hx i k hadm fun o _ => by
      have := ((hpaths (!k) (!k)).2.2 o (1,1,w/2) (Finset.mem_insert_self _ _)).2.2.1
      simp only [cutAssigned, ite_true] at this
      exact this
    refine visit_work hfirm (hcut x hx k) v1 ?_
    rw [show windows V (ageRadius X (level ρ n i)) D h w = _ from windows_units A _ D h w]
    exact v2

end TetrominoDeposition.Mix.Realize
