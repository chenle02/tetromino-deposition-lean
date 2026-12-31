/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(Control, MeshTransfer, Mesh, Estimates, Family).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

section

lemma portions_mono {S : Scales} {v : ℝ → ℝ} {s L L' : ℝ} {p : History}
    (h : Portions S (v 0) s L p) (hp : S.Physical v) (hs : 0 < s) (hL : L ≤ L') :
    Portions S (v 0) s L' p := by
  intro a b ha hb hab t ht
  obtain ⟨h₁,h₂⟩ := h a b ha hb hab ht
  have ht₀ := hs.trans_le ht
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hL (hp.pos t ht₀).le),?_⟩
  intro c d hc hd hca hda
  exact (h₂ c d hc hd hca hda).trans
    (mul_le_mul_of_nonneg_right hL (power_width_pos hp ht₀).le)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Basis Ω)

lemma Basis.control {K J e A : ℝ} (hK : 1 ≤ K) (hJ : 1 ≤ J) (he : 0 < e) (hA : 1 ≤ A) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, D.S.t₀ ≤ s → M ≤ s → ∀ a : ℝ, ∀ n : ℕ, ∀ l : Layout n,
      l.fits (M^J * D.W (s*M)) (K*D.W (s*M)) → ∀ r : Fin n → ℝ,
      D.law.real {ω | ∃ p, Qualified (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
        ¬ Portions D.S D.v s (M^e) p} ≤ M^(-A) := by
  obtain ⟨C,k,b,hC,ho⟩ := D.ordinary K hK
  filter_upwards [eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    control_scale hK hJ hA hC he k,control_scale hK hJ hA hC zero_lt_one b]
    with M hc hlog hk hb
  intro s hs hm a n l hl r
  have hM := hC.trans hc
  have hs₀ := zero_lt_one.trans_le (hM.trans hm)
  have h₁ := le_mul_of_one_le_right hs₀.le hM
  have h₂ := Real.one_le_rpow hM (zero_le_one.trans hJ)
  have hy : 1 ≤ (A+1)*Real.log M :=
    one_le_mul_of_one_le_of_one_le (hA.trans (le_add_of_nonneg_right zero_le_one)) hlog
  have h := ho a (s*M) s (M^J) ((A+1)*Real.log M) hs h₁ h₂ hy
  rw [mul_div_cancel_left₀ _ hs₀.ne'] at h
  rw [Real.rpow_one] at hb
  refine le_trans ?_ ((h (hb.trans hm) n l hl r).trans
    (control_noise (zero_lt_one.trans_le hM) hc))
  apply measureReal_mono _ (measure_ne_top D.law _)
  rintro ω ⟨p,hp,hbad⟩
  exact ⟨p,hp,fun hgood => hbad (portions_mono hgood D.physical hs₀ hk)⟩

end

section

variable {S : Scales} {v s A a T L b w W : ℝ} {n N : ℕ}
  {X : AxisZ} {l : Layout n} {r : Fin n → ℝ}

lemma mesh_transfer (hN : 1 ≤ N) (hL : 0 < L) (hT : N*L = T) (hs : s ≤ L)
    (hw : w + 2*(A*S.W L) ≤ W)
    (h : ∀ p, Qualified (slab a T X) (l.price r) b p → Portions S v s A p)
    (he : Wide a T b W l r X) :
    ∃ j < N, WideAt a T b w (meshLeft a L j) l r X ∨ WideAt a T b w (meshRight a L j) l r X := by
  obtain ⟨c,p,q,hp,hq,hpc,hqc,hd⟩ := he
  obtain ⟨j,hj,hc⟩ := mesh_cover hN hT ((slab_on (contender_slab hp)).mp hpc).2
  obtain ⟨hl,hg,hu⟩ := mesh_faces a hL hT hj
  have move (z : History) (hz : Qualified (slab a T X) (l.price r) b z) (hzc : z.On none c)
      (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      z.On none f ∧ |(z.site c:ℝ) - z.site f| ≤ A*S.W L := by
    have ho := (slab_on (contender_slab hz) (c := f)).mpr ⟨hf,hl.trans hf'.1,hf'.2.trans hu⟩
    have h₁ : z.On none (meshLeft a L j) :=
      (slab_on (contender_slab hz)).mpr ⟨.inl rfl,hl,hg.trans hu⟩
    have h₂ : z.On none (meshRight a L j) :=
      (slab_on (contender_slab hz)).mpr ⟨.inr (.inl rfl),hl.trans hg,hu⟩
    have hb := h z hz _ _ h₁ h₂ hg
    rw [mesh_span] at hb
    exact ⟨ho,(hb hs).2 c f hzc ho hc hf'⟩
  have lift (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      WideAt a T b w f l r X := by
    obtain ⟨h₁,hu₁⟩ := move p hp hpc f hf hf'
    obtain ⟨h₂,hu₂⟩ := move q hq hqc f hf hf'
    refine ⟨p,q,hp,hq,h₁,h₂,?_⟩
    rw [abs_sub_comm] at hu₂
    linarith only [hw,hd,hu₁,hu₂,abs_sub_le (p.site c:ℝ) (p.site f) (q.site c),
      abs_sub_le (p.site f:ℝ) (q.site f) (q.site c)]
  refine ⟨j,hj,?_⟩
  by_cases he : c = meshRight a L j
  · exact .inr (lift _ (.inr (.inl rfl)) ⟨hg,le_rfl⟩)
  · exact .inl (lift _ (.inl rfl) ⟨le_rfl,hg⟩)

end

section

namespace Basis

variable {Ω : Type*} [MeasurableSpace Ω] (D : Basis Ω)

lemma mesh {d C : ℝ} (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hC : 1 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, D.S.t₀ ≤ s → ∀ a : ℝ, ∀ n : ℕ,
      ∀ l : Layout n, ∀ r : Fin n → ℝ,
      D.law.real {ω | ∃ p, Qualified (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
        ¬ Portions D.S D.v s (M^(eta D.S d)) p} ≤ M^(-1:ℝ) →
      (∀ c ∈ Icc (before a) (after (a+s*M)), IsLayer none c →
        D.law.real {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)} ≤
          C*M^(-cutExponent D.S d)) →
      D.law.real {ω | Wide a (s*M) (D.B s)
        (M^(-meshExponent D.S d)*D.W (s*M)) l r (D.read ω)} ≤
        (1+4*C)*M^(-meshExponent D.S d) := by
  filter_upwards [mesh_ready D.physical hd] with M hr
  intro s hs a n l r hb hu
  obtain ⟨L,hl,hT,hw⟩ := hr.scale D.physical hd hs
  have hL := zero_lt_one.trans_le (D.physical.t₀_ge.trans (hs.trans hl))
  have hn := (hr.count D.physical hd).1
  let N := meshCount D.S M d
  let B := {ω | ∃ p, Qualified (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
    ¬ Portions D.S D.v s (M^(eta D.S d)) p}
  let E := fun c => {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)}
  let F := fun j => E (meshLeft a L j) ∪ E (meshRight a L j)
  have hf : ∀ j ∈ Finset.range N, D.law.real (F j) ≤ 2*(C*M^(-cutExponent D.S d)) := by
    intro j hj
    obtain ⟨hl,hg,hu'⟩ := mesh_faces a hL hT (Finset.mem_range.mp hj)
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hu _ ⟨hl,hg.trans hu'⟩ (.inl rfl)) (hu _ ⟨hl.trans hg,hu'⟩ (.inr (.inl rfl))))
  refine le_trans (b := D.law.real (B ∪ ⋃ j ∈ Finset.range N, F j)) (measureReal_mono ?_) ?_
  · intro ω he
    by_cases h : ω ∈ B
    · exact .inl h
    · have hh (p : History) (hp : Qualified (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p) :
          Portions D.S D.v s (M^(eta D.S d)) p :=
        Classical.byContradiction fun hg => h ⟨p,hp,hg⟩
      obtain ⟨j,hj,he'⟩ := mesh_transfer hn hL hT hl hw hh he
      exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,he'⟩)
  · refine (measureReal_union_le _ _).trans ((add_le_add hb ?_).trans (hr.loss D.physical hd hC))
    refine (measureReal_biUnion_finset_le (Finset.range N) F).trans
      ((Finset.sum_le_sum hf).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end Basis

end

section

/-- Bounds in M before the conversion back to T. Only the
physical scale and duration threshold enter the small scale. -/
def Estimates (μ : Measure AxisZ) (S : Scales) (J K d : ℝ) : Prop :=
  ∃ C t₀ : ℝ, 1 ≤ C ∧ S.t₀ ≤ t₀ ∧
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, t₀ ≤ s → M ≤ s →
    ∀ a : ℝ, ∀ n : ℕ, ∀ l : Layout n,
      l.fits (M^J * S.W (s*M)) (K*S.W (s*M)) →
      Diameter.Uniform μ (C*M^(-meshExponent S d)) (Hits a (s*M) (S.B s) l) ∧
      Diameter.Uniform μ (C*M^(-meshExponent S d))
        (Wide a (s*M) (S.B s) (M^(-meshExponent S d)*S.W (s*M)) l) ∧
      ∀ c ∈ Icc (before a) (after (a+s*M)), IsLayer none c →
        Diameter.Uniform μ (C*M^(-cutExponent S d))
          (WideAt a (s*M) (S.B s) (M^d*S.W s) c l)

/-- The polynomial allowance can be enlarged before fixing M. -/
def Family (μ : Measure AxisZ) (S : Scales) (K : ℝ) : Prop :=
  ∀ J : ℝ, 1 ≤ J → ∀ d ∈ Ioo (0:ℝ) (min S.a (1/4)), Estimates μ S J K d

lemma pick_d {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) :
    ∃ d, d ∈ Ioo (0:ℝ) (min S.a (1/4)) :=
  exists_between (lt_min h.a_pos (by norm_num))

end

section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (D : Basis Ω)
  {F : Window} {M s Z p d J H K a u : ℝ} {N n : ℕ} {l : Layout n} {c : Layer}

lemma Basis.family (hK : 1 ≤ K) : Family D.μ D.S K := by
  intro J hJ d hd
  obtain ⟨C⟩ := D.has_choice
  let A := 1+24/C.p
  have hp := C.p_pos
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA₀ := zero_lt_one.trans_le hA
  have hA' : A ≤ 1+4*A := by linarith only [hA]
  have hl := loss_ge hJ
  obtain ⟨_,_,_,he,_⟩ := power_pos D.physical hd
  refine ⟨1+4*A,C.t₀,hA.trans hA',C.t_ge,?_⟩
  filter_upwards [C.large hd hJ K,D.control hK hJ he hl,D.mesh hd hA] with M hM ho hm
  intro s hs hg a n l hfit
  have h := hM s hs
  have hM₁ : 1 ≤ M := by linarith only [h.allow.base]
  have ht := mul_pos (zero_lt_one.trans_le (D.physical.t₀_ge.trans h.threshold)) h.positive
  have hc := ho s h.threshold hg a n l hfit
  have hcut (c : Layer) (h₁ : c ∈ Icc (before a) (after (a+s*M))) (h₂ : IsLayer none c)
      (r : Fin n → ℝ) :
      D.law.real {ω | WideAt a (s*M) (D.B s) (M^d*D.W s) c l r (D.read ω)} ≤
        A*M^(-cutExponent D.S d) :=
    at_cut D hd hJ h h₁ h₂ hfit r none (hc r)
  have hw := Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg (mesh_pos D.physical hd).2)
  have hpos (e : ℝ) := mul_nonneg (hA₀.le.trans hA') (Real.rpow_nonneg h.positive.le e)
  refine ⟨D.uniform (hits_joint _ _ _ _) (hpos _) ?_,
    D.uniform (wide_joint _ _ _ _ _) (hpos _) ?_,?_⟩
  · rintro ⟨r,z⟩
    exact (at_cut D hd hJ h (start_layer a ht) (.inl rfl) hfit r (some z) (hc r)).trans
      (mul_le_mul hA' hw (Real.rpow_nonneg h.positive.le _) (hA₀.le.trans hA'))
  · intro r
    exact hm s h.threshold a n l r
      ((hc r).trans (Real.rpow_le_rpow_of_exponent_le hM₁ (neg_le_neg hl)))
      (fun c h₁ h₂ => hcut c h₁ h₂ r)
  · intro c h₁ h₂
    exact D.uniform (wide_at_joint _ _ _ _ _ _) (hpos _) fun r =>
      (hcut c h₁ h₂ r).trans (mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg h.positive.le _))

end

end TetrominoDeposition.Sh.Upright.Priced.Core
