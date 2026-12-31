/-
Le Chen. The assembly: `RadiiSupply` from the clauses over the list, with X08 and X10.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.ListTarget
public import TetrominoDeposition.Exchange.Radii.Success
public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Exchange.MatchTarget
import TetrominoDeposition.Exchange.Radii.Matched
import TetrominoDeposition.Exchange.Radii.Meet
import TetrominoDeposition.Exchange.Radii.Pool
import TetrominoDeposition.Exchange.Radii.Weigh
import TetrominoDeposition.Exchange.Radii.Choice
import TetrominoDeposition.Exchange.TimesBulk
import TetrominoDeposition.Exchange.TimesIntegral
import TetrominoDeposition.Exchange.TimesLoss
import TetrominoDeposition.Exchange.OptionsScales

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales side)
open Cell (AxisZ Horizon Tag)
open Graphical (Counts)
open Match (hole windows Admitted)

/-- The good set of the price sample is fine at the horizon of the size n. -/
lemma good_fine {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Counts} {B : Clock → Cell.Bits} (Rd : Reads α μ N B) {ζ : ℝ} {good : Set Clock}
    (h : GoodSet μ N B ζ good) (n : ℕ) : Fine N B ((n : ℝ) ^ (1+ζ)) good where
  counts := Rd.clocks.1.1
  bits := Rd.clocks.2.1
  meas := h.1
  clean := h.2.2.1
  start := h.2.2.2.2.1
  stop X hX i := by simpa using h.2.2.2.2.2 X hX i n 0

/-- The clause `visit`: the working windows of the two originals, at a firm point. -/
lemma visit_work {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {N : Clock → Counts}
    {B : Clock → Cell.Bits} {l : Bool → Ordered.Offers} {G : Set Pairs}
    {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
    {good : Set Clock} {μ : Measure Clock} {S : Scales} {r D h w L : ℝ} {x : Pairs} {k : Bool}
    (hx : Firm C A N B l good G (windows S r D h w) μ swap fill (hole S r D h) (hole S r D 1) x)
    (hc : 0 < (cutAt x k).1 ∧ (cutAt x k).1 < A)
    (hr : h*r ≤ (cutAt x k).1 ∧ h*r ≤ A - (cutAt x k).1)
    (hv : (windows S r D h w).Catches (systemAt C A N B l x k) L) :
    Work C A N B l good G (windows S r D h w) L μ swap fill (hole S r D h) (hole S r D 1)
      x k k := by
  have e : arrange swap (hole S r D 1) x k k = x := by simp [arrange]
  have hk := hx.2.1 k k
  rw [e] at hk
  refine ⟨?_, hx.2.2 k k hr.1 hr.2⟩
  rw [e]
  exact ⟨⟨hx.1, hk, hc⟩, hr, hv⟩

/-- X11 from the clauses over the list, X08 and X10. -/
theorem radii_of (many : ManySupply.{0}) (mat : Match.MatchSupply.{0}) (lists : ListSupply) :
    RadiiSupply := by
  classical
  intro α hα μ _ N B Rd h' f Q vel S phys hS hD hI hE hLn
  have hX10 := mat α hα Clock μ N B Rd.clocks S phys hLn
  obtain ⟨ρ₀, r0, r1, HC⟩ := choiceSupply many α hα μ N B Rd S phys hS hD hI hE
  refine ⟨ρ₀, r0, r1, ?_⟩
  intro b b₀ ρ ζ g η good hb hbb hρ hρ' hζ hζρ hη hη1 hη2 hg0 hg1 hg2 hgood F hreg htails hlog
  have HC := HC b b₀ ρ ζ g η good hb hbb hρ hρ' hζ hζρ hη hη1 hη2 hg0 hg1 hg2 hgood hreg htails hlog
  intro ε he he1
  have hρ2 : ρ < 1/2 := hρ'.trans_lt r1
  -- the readers, the path estimates and the constant Z of the tests
  obtain ⟨s₀, hs0, Hs⟩ := hS (1-ρ/2) (1-ρ/4) 6 (by linarith) (by linarith) (by linarith)
  obtain ⟨U, Gd, hU, -, hRare, hFreq, hGd, hPath⟩ := Hs s₀ hs0 le_rfl
  obtain ⟨Z, K, hZ, hK, hfr⟩ := hFreq (1/100) 20 (by norm_num) (by norm_num)
  obtain ⟨C, hC, hm, HA⟩ := operations_at Rd
  obtain ⟨E, HE⟩ := path_bounds hPath hZ
  -- D, then ξ, w, ξ' and the discarded sets
  obtain ⟨D₀, D₁, d0, d1, HD⟩ := hX10 E
  let Λ : ℝ := E.C * (1+1+1)^E.k
  have hΛ : 0 < Λ := mul_pos (zero_lt_one.trans_le E.one) (by positivity)
  let D : ℝ := max D₁ (2*Λ+1)
  have hDΛ : 2*Λ < D := (lt_add_one _).trans_le (le_max_right _ _)
  have hD1 : 1 ≤ D := (d0.trans d1).trans (le_max_left _ _)
  obtain ⟨ξ, hξ, hξ1, Hξ⟩ := HC C hC D₀ d0
  obtain ⟨w, w0, w1, Hw⟩ := HD D (le_max_left _ _) ξ hξ hξ1
  obtain ⟨ξ', hξ', hξξ, bad, hbad, Hbad⟩ := Hξ w w0
  obtain ⟨Φ', h₀, hΦ', h00, h01, Hh⟩ := Hw ξ' hξ' hξξ
  -- the tests, with the triple of the visit, and h dyadic
  let Φ : Finset (ℝ × ℝ × ℝ) := insert (1,1,w/2) Φ'
  have hΦ : ∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2 := by
    intro φ hφ
    rcases Finset.mem_insert.1 hφ with rfl | hφ
    · exact ⟨le_rfl, le_rfl, half_pos w0⟩
    · exact hΦ' φ hφ
  obtain ⟨h₁, h10, Hh1⟩ := HE Φ hΦ
  let δ : ℝ := E.δ 1 1 (w/2)
  have hδ : 0 < δ := E.pos 1 1 (w/2) le_rfl le_rfl (half_pos w0)
  obtain ⟨e₀, he₀⟩ := exists_pow_lt_of_lt_one (lt_min h00 (lt_min h10 hδ))
    (by norm_num : (1/2 : ℝ) < 1)
  let e : ℕ := e₀ + 2
  let h : ℝ := 1/2^e
  have hh0 : 0 < h := by positivity
  have hh : h ≤ (1/2 : ℝ)^e₀ := by
    have : h = (1/2 : ℝ)^e := by simp [h]
    rw [this]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  have hm3 := hh.trans he₀.le
  have hhh₀ : h ≤ h₀ := hm3.trans (min_le_left _ _)
  have hhh₁ : h ≤ h₁ := hm3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ : h ≤ δ := hm3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh2 : h < 1/2 := by linarith
  -- the slack t, the change and its constants, the distance of the guard
  obtain ⟨t, ht, Ht⟩ := Hh h hh0 hhh₀
  obtain ⟨q₀, M, r₀, hq, hM, -, HR⟩ := Ht (ε^200) (by positivity)
    (pow_lt_one₀ he.le he1 (by norm_num))
  obtain ⟨b₁, hb1, Hb⟩ := lists α μ N B Rd (Cell.stored_meas Rd.clocks) C hC hm S vel phys U s₀ hU
    hRare e M (q₀/2) ε (by omega) hM (half_pos hq) he
  have Hb := Hb D Z (Gd D) hD1 hZ (hGd D hD1)
  refine ⟨M+1, q₀/2, K, b₁, bad, by linarith, half_pos hq, hK, hb1, hbad, ?_⟩
  -- the size n
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have big (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) ^ (1-ρ/2) :=
    ((tendsto_rpow_atTop (by linarith)).comp hcast).eventually_ge_atTop x
  have hFα : 0 < F.α := hα
  filter_upwards [big r₀, big (Variables.radius (e+1)), eventually_ge_atTop 1,
    Hbad D h t Λ δ hδ hh0 hhδ (by linarith) ht hΛ hDΛ, hcast.eventually hfr,
    hcast.eventually (Hh1 h hh0 hhh₁), Family.bulk_pos (F := F) hFα hζ hρ]
    with n n1 n2 n3 n4 n5 n6 n7
  intro l₀ l₁ al₀ al₁
  let l : Bool → Ordered.Offers := fun k => if k then l₁ else l₀
  have al : ∀ k, (l k).allowed n (F.W n) F.g := by intro k; cases k; exacts [al₀, al₁]
  have ch := n4 l al
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n3
  have lev (i : Fin (Ordered.dyadicCount n ρ)) :
      (n:ℝ) ^ (1-ρ/2) ≤ Variables.radius (level ρ n i) ∧
        Variables.radius (level ρ n i) ≤ (n:ℝ) ^ (1-ρ/4) :=
    radius_range (by linarith) hn1 (level_mem i)
  have hle (i : Fin (Ordered.dyadicCount n ρ)) : e + 1 ≤ level ρ n i := by
    have := n2.trans (lev i).1
    unfold Variables.radius at this
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 this
  have hr (i : Fin (Ordered.dyadicCount n ρ)) : 0 < Variables.radius (level ρ n i) :=
    Variables.radius_pos _
  have : IsProbabilityMeasure (F.bulkLaw ρ n) :=
    normal_prob n7 (Family.bulk_top (F := F) α.2.2 (by change ζ < 1/2; linarith) ρ n3)
  obtain ⟨G, swap, fill, op, laws⟩ := HA (F.N n)
  have law := laws (F.bulkLaw ρ n)
  have hF : Fine N B (F.N n) good := good_fine Rd hgood n
  let L : ℝ := Real.log (2+n) ^ b₀
  have hL : 0 < L := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  -- X10 at every radius, on one space of randomness
  choose σ Rt mR κ pκ pts c hAdds Hrest using fun i => HR _ (n1.trans (lev i).1)
  choose hlaw gd hgm hgp hgs hgX using fun i => Hrest i μ Rd.law
  obtain ⟨R', mR', κ', pκ', pts', c', P1, P2, P3⟩ := pool (μ := μ.prod μ) κ
    (g := gd) hAdds hlaw hgX
  -- the shell events, inside the firm points
  let K₀ : Set Pairs := {z | ∀ i, Firm C (F.N n) N B l good G
    (windows S (Variables.radius (level ρ n i)) D h w) μ swap fill
    (hole S (Variables.radius (level ρ n i)) D h) (hole S (Variables.radius (level ρ n i)) D 1) z}
  have hK₀ : ∀ᵐ z ∂Ordered.jointLaw (F.bulkLaw ρ n) μ, z ∈ K₀ := by
    refine ae_all_iff.2 fun i => firm_ae Rd hF hgood.2.1 hC hm op law
      (hole_small (hr i).le (by linarith)) rfl (mul_pos hh0 (hr i)).le fun j => ?_
    unfold hole
    split_ifs
    · exact le_rfl
    · exact zero_le
  let wt := weights N B μ α ζ g b₀ (fun n => S.W n) good bad n l
  obtain ⟨K₁, hKs, hKm, hKa, HL⟩ := Hb ρ n hle (F.N n) l good G swap fill (F.bulkLaw ρ n) hF op law
    wt w L E Φ (fun i z hz hzg J hJ k => n6 D hD1 _ (lev i).1 (lev i).2 z hz hzg J hJ k)
    R' κ' pts' c' P1 P2 (K * (n:ℝ) ^ (-20 : ℝ)) (n5 Z le_rfl D hD1).1 (n5 Z le_rfl D hD1).2 K₀ hK₀
  let V := undiscarded F bad ρ n l
  have hcut : ∀ x ∈ V, ∀ k, 0 < (cutAt x k).1 ∧ (cutAt x k).1 < F.N n := by
    intro x hx k
    obtain ⟨c1, c2, -⟩ := (hx k).1
    have c3 : (0:ℝ) < (n:ℝ) ^ (1-ρ/8) := Real.rpow_pos_of_pos (by linarith) _
    constructor <;> linarith
  obtain ⟨N₀, HN⟩ := matching_list (l := l) (wt := wt) (b := b₁) (Z := Z) (σ := s₀) (V := V)
    Rd hC hm hF hgood.2.1 op law phys hU hD1 hh0 hh2 P1 hM.le P2 hKm hKa hgm hgs hgp
    (Finset.subset_insert (1,1,w/2) Φ') (q := q₀/2) hL ch.slack
    (fun i => by simpa only [mul_div_cancel₀ q₀ (two_ne_zero' ℝ)] using P3 i) hcut
    fun x hx i k => ch.original x hx i k
  let ex i := missed hC (F.N n) (gd i) (N₀ i)
  let un (k : Bool) (i : Fin (Ordered.dyadicCount n ρ)) :=
    unmet C (F.N n) N B l S D₀ ξ ξ' w (Variables.radius (level ρ n i)) k
  let ready i := {x | x ∉ ex i ∧ x ∉ un false i ∧ x ∉ un true i}
  let p := family hC (F.N n) N B l good G μ swap fill wt S (vel 0) D h w L U s₀ Z E Φ ρ n b₁ c' K₁ V
    ready
  let T : Ordered.Tests Pairs (Ordered.dyadicCount n ρ) :=
    { V := V, shell := fun i => (p i).Eᶜ, extra := ex
      guard := fun i => ((p i).d.guardTest κ' (q₀/2))ᶜ, left := un false, right := un true }
  obtain ⟨loc, sh⟩ := HL ready T ch.regular (fun _ => rfl) fun _ => rfl
  refine ⟨K * (n:ℝ) ^ (-20 : ℝ), by positivity, le_rfl, Clock × Clock, R', Option Signature,
    inferInstance, mR', μ.prod μ, κ', inferInstance, pκ', T, p, ?_⟩
  refine ⟨ch.support, loc, sh, fun i => ?_, ⟨fun x hx i => hx, fun x hx i hxE k => ?_⟩,
    ⟨fun x hx => ch.meetings x hx false, fun x hx => ch.meetings x hx true⟩,
    HN ready T (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => Iff.rfl⟩
  · exact patch_windows hC rfl hF op law hL (hr i) hh0 (by linarith)
      (mul_nonneg (by linarith) (pow_pos (phys.pos _ (hr i)) 2).le)
  · have hfirm := (hKs hxE.1.2).1 i
    have hk := hfirm.2.1 k k
    simp only [arrange, ite_true] at hk
    have hadm : (systemAt C (F.N n) N B l x k).Admissible :=
      ready_admissible hF hC op ⟨hfirm.1, hk, hcut x hx k⟩
    have hpaths := sh.paths i x hxE
    obtain ⟨v1, v2⟩ := ch.visit x hx i k hadm fun o _ => by
      have := ((hpaths (!k) (!k)).2.2 o (1,1,w/2) (Finset.mem_insert_self _ _)).2.2.1
      simp only [Match.assigned, ite_true] at this
      exact this
    exact visit_work hfirm (hcut x hx k) v1 v2

end TetrominoDeposition.Exchange.Radii
