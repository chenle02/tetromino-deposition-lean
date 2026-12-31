/-
Le Chen. The cover part of L:rc-four: centres, local events, their probability, and the
shortfall with the penalty on every subinterval. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Centres
public import TetrominoDeposition.Ring.FourCover.Probability
public import TetrominoDeposition.Ring.FourCover.Cuts
public import TetrominoDeposition.Ring.FourCover.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Box Lift Returns FourCover

namespace FourCover

lemma interval_ball (z : ℤ) (ρ : ℝ) :
    {x : ℤ | |(x:ℝ) - z| ≤ ρ} = Icc (z - ⌊ρ⌋) (z + ⌊ρ⌋) := by
  ext x
  simp only [mem_ofPred_eq,mem_Icc]
  have e : |(x:ℝ) - z| = ((|x - z| : ℤ) : ℝ) := by rw [Int.cast_abs,Int.cast_sub]
  rw [e,← Int.le_floor,abs_le]
  constructor
  · rintro ⟨h1,h2⟩
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    constructor <;> linarith

/-- A site near the path start lies in the interval of the centre of
the start, at the same lift. -/
lemma in_cover {L : ℕ} {x z l k e : ℤ} {W ρ : ℝ} (hx : |((x - z - k*L : ℤ) : ℝ)| ≤ W)
    (hl : |l - x| ≤ e) (hρ : W + e ≤ ρ) :
    z - ⌊ρ⌋ + k*L ≤ l ∧ l ≤ z + ⌊ρ⌋ + k*L := by
  have tri : |l - z - k*L| ≤ e + |x - z - k*L| := by
    have := abs_sub_le l x (z + k*L)
    rw [show l - (z + k*L) = l - z - k*L by ring,show x - (z + k*L) = x - z - k*L by ring] at this
    linarith
  have hx' : ((|x - z - k*L| : ℤ) : ℝ) ≤ W := by rw [Int.cast_abs]; exact hx
  have h2 : ((|l - z - k*L| : ℤ) : ℝ) ≤ (e:ℝ) + ((|x - z - k*L| : ℤ) : ℝ) := by
    exact_mod_cast tri
  have h3 : |l - z - k*L| ≤ ⌊ρ⌋ := Int.le_floor.mpr (by linarith)
  rw [abs_le] at h3
  constructor <;> linarith

end FourCover

/-- Each centre carries the shortfall test on its whole interval and the
box test on its subintervals, read on the duplicated ring. The two tests
are decreasing, so association multiplies their probabilities over the
centres. On the joint event, a path is cut where it first moves R from
the previous cut: a short piece lies in one interval, so the box test
bounds it, and the cuts add a gain from each completed piece. -/
theorem fourCoverBound.{u} : FourCoverBound.{u} := by
  intro α ha
  obtain ⟨exist,box⟩ := conditionalBox.{u}.2 α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc δ t₁ p hδ hp
  obtain ⟨K,hK,hbox⟩ := box B t₀ a R A c hr hA hc
  have hK0 : 0 < K := by linarith
  obtain ⟨u,hu⟩ : ∃ u : ℝ, u = max 1 (Real.log (2*K)) := ⟨_,rfl⟩
  have hu1 : 1 ≤ u := hu ▸ le_max_left _ _
  have hu2 : Real.log (2*K) ≤ u := hu ▸ le_max_right _ _
  obtain ⟨D₀,hD₀,hD₀big⟩ := choose_radius (K := K) (u := u) (δ := δ) hK0.le (by linarith) hδ.le
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M = K * (u + Real.log (2 + D₀)) := ⟨_,rfl⟩
  have hlog0 : 0 ≤ Real.log (2 + D₀) := Real.log_nonneg (by linarith)
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg hK0.le (by linarith)
  have hDM : 7 + 8*M + 4*δ ≤ D₀ := by rw [hM]; exact hD₀big
  have hp1 := hp 1 le_rfl
  obtain ⟨q₀,hq⟩ : ∃ q : ℝ, q = min (p 1) 1 / 2 := ⟨_,rfl⟩
  have hq0 : 0 < q₀ := by rw [hq]; exact half_pos (lt_min hp1 one_pos)
  have hqp : q₀ ≤ p 1 * (1/2) := by rw [hq]; have := min_le_left (p 1) 1; linarith
  have hq1 : q₀ ≤ 1 := by rw [hq]; have := min_le_right (p 1) 1; linarith
  have hlq : Real.log q₀ ≤ 0 := Real.log_nonpos hq0.le hq1
  obtain ⟨C₀,hC⟩ : ∃ C : ℝ, C = max (2*D₀+3) (2 - 2*Real.log q₀) := ⟨_,rfl⟩
  have hC1 : 2*D₀+3 ≤ C₀ := hC ▸ le_max_left _ _
  have hC2 : 2 - 2*Real.log q₀ ≤ C₀ := hC ▸ le_max_right _ _
  obtain ⟨S,hSt₀,hSt₁,hSB⟩ := large_scale hr t₁
  have hKu : K * Real.exp (-u) ≤ 1/2 := by
    have h1 : Real.exp (-u) ≤ Real.exp (-Real.log (2*K)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log _),Real.exp_log (by linarith)] at h1
    calc K * Real.exp (-u) ≤ K * (2*K)⁻¹ := mul_le_mul_of_nonneg_left h1 hK0.le
      _ = 1/2 := by field_simp
  refine ⟨M,D₀,q₀,C₀,S,hM0,hD₀,hq0,by linarith,hSt₀,hSt₁,?_⟩
  intro Ω _ P _ N Kb hm v hpen hb X s t hst hS b r L _ hL
  have ht0 : t₀ ≤ (t:ℝ) - s := hSt₀.trans hS
  have ht1 : t₁ ≤ (t:ℝ) - s := hSt₁.trans hS
  have hb2 : 2 ≤ b := hSB _ hS
  have hb0 : 0 < b := by linarith
  have hW : 4 ≤ b^2 := by nlinarith
  have hspeed := Cell.speed_bounds (Cell.cell_inputs hm) .output 0
  have hv : 0 ≤ v := zero_le_one.trans hspeed.1
  have hrb : (r:ℝ) ≤ D₀ * b^2 := Int.floor_le _
  have hLr : (2*D₀+3) * b^2 ≤ L := (mul_le_mul_of_nonneg_right hC1 (by positivity)).trans hL
  have h2L : 2 * b^2 ≤ (L:ℝ) := by nlinarith
  have h2r : 2*r < (L:ℤ) := by
    have : 2*(r:ℝ) < L := by nlinarith
    exact_mod_cast this
  have hL3 : 3 ≤ L := by
    have : (3:ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  obtain ⟨cs,hcard,hcov,hsep⟩ := centres_exist L (b^2) 2 hW le_rfl h2L
  let E : ℤ → Set Data := fun z =>
    shortTest (Icc (z-r) (z+r)) s t z (b^2) (v * ((t:ℝ) - s) - δ * b) ∩
      boxTest (Icc (z-r) (z+r)) s t v (1/(2*b)) (M*b)
  have hEm : ∀ z, MeasurableSet (E z) := fun z =>
    (shortTest_meas _ _ _ _ _ _).inter (boxTest_meas _ _ _ _ _ _)
  have hEl : ∀ z, ∀ D D' : Data, D ≤ D' → D' ∈ E z → D ∈ E z := fun z D D' hD h' =>
    ⟨shortTest_lower hD h'.1,boxTest_lower hD h'.2⟩
  have hprob : ∀ z ∈ cs,
      q₀ ≤ P.real {ω | X ω ∈ {Y | ringData L (Icc (z-r) (z+r)) s t Y ∈ E z}} := by
    intro z _
    have hinj := inj_interval L z r h2r
    have hp1' : p 1 ≤ P.real {ω | Cell.fieldOf (N ω) (Kb ω) ∈ {Y | ringData L (Icc (z-r) (z+r))
        s t Y ∈ shortTest (Icc (z-r) (z+r)) s t z (b^2) (v * ((t:ℝ) - s) - δ * b)}} := by
      rw [ring_prob hm L hinj s t (shortTest_meas _ _ _ _ _ _)]
      exact short_lower hm hb hst ht1 _ z
    have hf0 := (hbox Ω P N Kb hm hpen s t hst ht0 (z:ℝ) D₀ u hD₀ hu1).2
    have hf : P.real {ω | ¬ allSubintervals (Icc (z-r) (z+r)) s t v (1/(2*b)) (M*b)
        (N ω) (Kb ω)} ≤ 1/2 := by
      rw [show M*b = K*b*(u + Real.log (2+D₀)) by rw [hM]; ring,
        show Icc (z-r) (z+r) = {x : ℤ | |(x:ℝ) - z| ≤ D₀*b^2} from (interval_ball z _).symm]
      exact hf0.trans hKu
    have hp2' : (1/2:ℝ) ≤ P.real {ω | Cell.fieldOf (N ω) (Kb ω) ∈ {Y | ringData L
        (Icc (z-r) (z+r)) s t Y ∈ boxTest (Icc (z-r) (z+r)) s t v (1/(2*b)) (M*b)}} := by
      rw [ring_prob hm L hinj s t (boxTest_meas _ _ _ _ _ _)]
      exact box_lower hm _ hst hv hf
    exact hqp.trans (pair_lower hm L _ s t (shortTest_meas _ _ _ _ _ _)
      (boxTest_meas _ _ _ _ _ _) (fun D D' hD h' => shortTest_lower hD h')
      (fun D D' hD h' => boxTest_lower hD h') hp1.le hp1' hp2')
  have hGm : ∀ z ∈ cs, MeasurableSet {Y | ringData L (Icc (z-r) (z+r)) s t Y ∈ E z} :=
    fun z _ => ringData_meas L _ s t (hEm z)
  have hGd : ∀ z ∈ cs, Cell.MonotoneByInsertion P α X false
      {Y | ringData L (Icc (z-r) (z+r)) s t Y ∈ E z} :=
    fun z _ => ring_decreasing P α X L _ s t (hEl z)
  refine ⟨cs,fun z => {Y | ringData L (Icc (z-r) (z+r)) s t Y ∈ E z},
    fun z _ => inj_interval L z r h2r,?_,hcov,hsep,fun z _ => ⟨E z,hEm z,rfl⟩,hGm,hGd,
    hprob,?_,?_⟩
  · refine hcard.trans ?_
    gcongr
    linarith
  · intro n m hn hall w
    have hG := fun z (hz : z ∈ cs) (k : ℤ) =>
      ring_readers_shift hL3 hn m (inj_interval L z r h2r) hst hv (hall z hz) k
    obtain ⟨R',hR'⟩ : ∃ R' : ℤ, R' = ⌈4*(2*M+δ)*b^2⌉ := ⟨_,rfl⟩
    have hpos : 0 < 4*(2*M+δ)*b^2 := by
      have : 0 < 2*M+δ := by linarith
      positivity
    have hRβ : 4*(2*M+δ)*b^2 ≤ R' := hR' ▸ Int.le_ceil _
    have hR1 : 1 ≤ R' := by
      have : 0 < ⌈4*(2*M+δ)*b^2⌉ := Int.ceil_pos.mpr hpos
      omega
    have hRup : (R':ℝ) < 4*(2*M+δ)*b^2 + 1 := hR' ▸ Int.ceil_lt_add_one _
    have hrad : b^2 + ((R' + 4 : ℤ) : ℝ) ≤ D₀ * b^2 := by
      have := mul_le_mul_of_nonneg_right hDM (by positivity : (0:ℝ) ≤ b^2)
      push_cast
      nlinarith
    have hpre : ∀ a' b' : Time, a' ≤ b' → w a' <+: w b' :=
      fun a' b' h => prefix_double (prefix_word L hn m) a' b' h
    let Pv : Set ℤ → Prop := fun V =>
      ∃ z ∈ cs, ∃ k : ℤ, ∀ l ∈ V, z - r + k*L ≤ l ∧ l ≤ z + r + k*L
    have hwin : ∀ a' b' : Time, s ≤ a' → a' ≤ b' → b' ≤ t → ∀ (x y q : ℤ) (V : Set ℤ), Pv V →
        traceRing ((w b').drop (w a').length) x y q V →
        bound v (1/(2*b)) (M*b) a' b' x y q := by
      rintro a' b' ha' hab hb' x y q V ⟨z,hz,k,hV⟩ hpath
      change traceRing ((doubled (word L n m b')).drop (doubled (word L n m a')).length)
        x y q V at hpath
      rw [window_word hn m hab] at hpath
      exact (hG z hz k).2 a' b' ha' hab hb' x y q V hV hpath
    have hpiece : ∀ (a' b' : Time) (i j : ℕ), s ≤ a' → a' ≤ b' → b' ≤ t →
        (w s).length ≤ i → i ≤ j → cut w a' i → cut w b' j →
        ∀ (x y q : ℤ) (V : Set ℤ), (∀ l ∈ V, |l - x| ≤ R' + 4) →
        traceRing (((w b').take j).drop i) x y q V →
        bound v (1/(2*b)) (M*b) a' b' x y q := by
      intro a' b' i j ha' hab hb' hsi hij hi hj x y q V hV hpath
      obtain ⟨z,hz,k,hk⟩ := hcov x
      exact window_cut w s t hv Pv hwin ha' hab hb' hsi hij hi hj
        ⟨z,hz,k,fun l hl => in_cover hk (hV l hl) hrad⟩ hpath
    have hce : ∀ (a' b' : Time) (i j k : ℕ), a' ≤ b' → cut w a' i → cut w b' j → i ≤ k →
        k ≤ j → ∃ τ, a' ≤ τ ∧ τ ≤ b' ∧ cut w τ k :=
      fun a' b' i j k hab hi hj hik hkj => cut_exists hn m hab hi hj hik hkj
    have hcb := cut_bounds w s t hb0 hM0 hδ.le hR1 hRβ hpre hce hpiece
    refine ⟨?_,?_⟩
    · intro x y q V hpath
      have hcs : cut w s (w s).length :=
        ⟨le_rfl,fun r' hr' => (hpre r' s hr'.le).length_le⟩
      have hct : cut w t (w t).length :=
        ⟨le_rfl,fun r' hr' => (hpre r' t hr'.le).length_le⟩
      have hl : (w s).length ≤ (w t).length := (hpre s t hst).length_le
      have hp' : traceRing (((w t).take (w t).length).drop (w s).length) x y q V := by
        rwa [List.take_length]
      have key := hcb _ s t _ _ le_rfl le_rfl hst le_rfl le_rfl hl hcs hct x y q V hp'
      by_cases hex : ∃ l ∈ V, R' ≤ |l - x|
      · have h2 := key.2 hex
        have : 0 ≤ 1/(4*b) * |(x:ℝ) - y| := by positivity
        linarith
      · push Not at hex
        obtain ⟨z,hz,k,hk⟩ := hcov x
        change traceRing ((doubled (word L n m t)).drop (doubled (word L n m s)).length)
          x y q V at hpath
        rw [window_word hn m hst] at hpath
        exact (hG z hz k).1 x y q V hk
          (fun l hl => in_cover hk ((hex l hl).le.trans (by linarith)) hrad) hpath
    · intro a₁ a₂ h1 h12 h2 i j hsi hij hi hj x y q V hpath
      exact (hcb (j - i) a₁ a₂ i j le_rfl h1 h12 h2 hsi hij hi hj x y q V hpath).1
  · have hall := FourCover.all_lower hm cs _ hGm hGd hq0.le hprob
    refine le_trans ?_ hall
    rw [← Real.exp_log hq0,← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hy : 0 ≤ (L:ℝ) / b^2 := by positivity
    have h1 : 2 * L / b^2 * Real.log q₀ ≤ (cs.card : ℝ) * Real.log q₀ :=
      mul_le_mul_of_nonpos_right hcard hlq
    rw [mul_div_assoc] at h1 ⊢
    have h3 : 0 ≤ (L:ℝ) / b^2 * (C₀ + 2 * Real.log q₀) := mul_nonneg hy (by linarith)
    nlinarith

end TetrominoDeposition.Ring
