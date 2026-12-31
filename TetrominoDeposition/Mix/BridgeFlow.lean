/-
Le Chen. Proof of `StickyBridge`, step 3, on fixed clocks in physical time: the evolution of
the marked line, scaled by d and without its drift, is a trajectory of the E clocks with the
noise of the S marks.
-/
module

public import TetrominoDeposition.Mix.BridgePaths
public import TetrominoDeposition.Cell.RealRow

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Bridge

open Graphical Cell

variable {n : Counts} {b : Bits} {d κ : ℝ} {s t : Time} {i : ℤ}

lemma step_sticky (h : Profile ℝ) :
    realStep (cell true) 0 h = max (h 0 + 1) (max (h (-1)) (h 1)) := by
  obtain ⟨-,hr,hw⟩ := cell_data true
  have h0 := hw 0 (by rw [hr]; simp)
  have h1 := hw 1 (by rw [hr]; simp)
  have h2 := hw (-1) (by rw [hr]; simp)
  simp only [one_ne_zero, neg_eq_zero, ite_true, ite_false] at h0 h1 h2
  rw [realStep, hr]
  simp only [ite_true, Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
    image_singleton, h0, h1, h2, Int.cast_one, Int.cast_zero, add_zero]
  rw [csSup_insert (by simp) (by simp), sSup_pair]
  exact max_left_comm _ _ _

lemma step_plain (h : Profile ℝ) : realStep (cell false) 0 h = h 0 + 1 := by
  obtain ⟨-,hr,hw⟩ := cell_data false
  have h0 := hw 0 (by rw [hr]; simp)
  simp only [ite_true] at h0
  rw [realStep, hr]
  simp [h0]

/-- The value just before a mark, read at an age after which nothing happens. -/
lemma before_mark {A : Type*} [TopologicalSpace A] [T2Space A] {f : Time → A} {p u : Time}
    (hp : p < u) (h : ∀ v ∈ Ioo p u, f v = f p) : leftLim f u = f p := by
  have := nhdsLT_neBot_of_exists_lt ⟨p,hp⟩
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hp] with v hv
  exact (h v hv).symm

/-- Between E marks a height grows by the number of S marks. -/
theorem flow_rise (hn : good n) (h : Profile ℝ) {t : Time} (hst : s ≤ t)
    (he : stream true n b i s = stream true n b i t) :
    flow realStep n (marks b) 0 h t i - flow realStep n (marks b) 0 h s i =
      (stream false n b i t : ℝ) - stream false n b i s := by
  obtain ⟨-,-,quiet,step⟩ := flow_solution reads_real hn (marks b) 0 h
  have hE := ((decomposition n hn.1 b).2 true).1
  have hS := ((decomposition n hn.1 b).2 false).1
  have still {p v : Time} (hpv : p ≤ v) (hq : ∀ z ∈ Ioc p v, ¬ ring n i z) :
      flow realStep n (marks b) 0 h v i = flow realStep n (marks b) 0 h p i ∧
        stream false n b i v = stream false n b i p :=
    ⟨(quiet i p v (zero_le) hpv fun z hz hc => hq z hz (cover_iff.mp hc)).symm,
      count_same hS hpv fun z hz hr => hq z hz ((stream_iff hn.1 _).mp hr).1⟩
  rcases last_or_none hn.1 (marks b) i (w := Ioc s t) (t := t) (fun v hv => hv.2)
    with no | ⟨u,j,g,hu,⟨hr,rfl⟩,hit,last⟩
  · obtain ⟨h1,h2⟩ := still hst fun z hz hr => no z hz (cover_iff.mpr hr)
    rw [h1, h2, sub_self, sub_self]
  · obtain rfl : i = j := by
      have := hit
      rw [marks, (cell_data _).1, Finset.mem_singleton] at this
      exact sub_eq_zero.mp this
    have hb : b (i,leftLim (n i) u) = false := by
      by_contra hb
      have hr' := (stream_iff hn.1 true).mpr ⟨hr,by simpa using hb⟩
      have h1 := (hE i).2.1.le_leftLim hu.1
      have h2 := (hE i).2.1 hu.2
      exact absurd (hr'.2.trans_le h2) (by rw [← he]; exact h1.not_gt)
    have hu0 : 0 < u := hr.1
    have := nhdsLT_neBot_of_exists_lt ⟨0,hu0⟩
    obtain ⟨p,hp,hq⟩ := ((show ∀ᶠ p in 𝓝[<] u, p ∈ Ioo s u from Ioo_mem_nhdsLT hu.1).and
      (Graphical.quiet_left hn.1 (marks b) i u)).exists
    have hq' z (hz : z ∈ Ioo p u) (hr : ring n i z) := hq z hz (cover_iff.mpr hr)
    have hf : leftLim (fun t => flow realStep n (marks b) 0 h t i) u =
        flow realStep n (marks b) 0 h p i :=
      before_mark hp.2 fun v hv =>
        (still hv.1.le fun z hz => hq' z ⟨hz.1,hz.2.trans_lt hv.2⟩).1
    have hc : leftLim (stream false n b i) u = stream false n b i p :=
      before_mark hp.2 fun v hv =>
        (still hv.1.le fun z hz => hq' z ⟨hz.1,hz.2.trans_lt hv.2⟩).2
    have hj := step u hu0 i (cell false) ⟨hr,congrArg cell hb⟩ 0
      (by rw [(cell_data _).1]; simp)
    rw [step_plain, add_zero, hf] at hj
    have hk := ((hS i).2.2.2.2 u ((stream_iff hn.1 false).mpr ⟨hr,hb⟩)).1
    rw [hc] at hk
    obtain ⟨h1,h2⟩ := still hu.2 fun z hz hr =>
      hz.1.not_ge (last z ⟨hu.1.trans hz.1,hz.2⟩ (cover_iff.mpr hr))
    have hlt : n i p < n i t :=
      (((hn.1 i).2.1.le_leftLim hp.2).trans_lt hr.2).trans_le ((hn.1 i).2.1 hu.2)
    have ih := flow_rise hn h (t := p) hp.1.le
      (((hE i).2.1 hp.1.le).antisymm (he ▸ (hE i).2.1 (hp.2.le.trans hu.2)))
    rw [h1, h2, hj, hk]
    push_cast
    linear_combination ih
termination_by n i t

/-- The scaled evolution is a trajectory. -/
theorem flow_path (hn : good n) (b : Bits) (hd : 0 < d) (κ : ℝ) (f : Profile ℝ) :
    NoisePath d (stream true n b) (plain d κ n b) f (fun i t =>
      d * flow realStep n (marks b) 0 (fun j => f j / d) t i - κ * t) := by
  obtain ⟨init,cad,-,step⟩ := flow_solution reads_real hn (marks b) 0 (fun j => f j / d)
  have hc (i : ℤ) : IsCadlag fun t : Time =>
      d * flow realStep n (marks b) 0 (fun j => f j / d) t i - κ * t :=
    (cad i).continuous_comp₂ (continuous_const.mul NNReal.continuous_coe).isCadlag
      (φ := fun x y => d * x - y) (by fun_prop)
  have hl (i : ℤ) {u : Time} (hu : 0 < u) : leftLim (fun t : Time =>
      d * flow realStep n (marks b) 0 (fun j => f j / d) t i - κ * t) u =
      d * leftLim (fun t => flow realStep n (marks b) 0 (fun j => f j / d) t i) u - κ * u := by
    have := nhdsLT_neBot_of_exists_lt ⟨0,hu⟩
    exact leftLim_eq_of_tendsto ((((cad i).tendsto_nhdsLT_leftLim u).const_mul d).sub
      (((NNReal.continuous_coe.tendsto u).mono_left nhdsWithin_le_nhds).const_mul κ))
  intro i
  refine ⟨?_,hc i,fun s t hst he => ?_,fun u hu hr => ?_⟩
  · simp only [init 0 le_rfl, NNReal.coe_zero, mul_zero, sub_zero]
    exact mul_div_cancel₀ _ hd.ne'
  · have := flow_rise hn (fun j => f j / d) hst he
    unfold plain
    linear_combination d * this
  · obtain ⟨h1,h2⟩ := (stream_iff (b := b) hn.1 true).mp ⟨hu,hr⟩
    have hj := step u hu i (cell true) ⟨h1,congrArg cell h2⟩ 0 (by rw [(cell_data _).1]; simp)
    rw [step_sticky] at hj
    simp only [add_zero, ← sub_eq_add_neg] at hj
    rw [hl i hu, hl (i-1) hu, hl (i+1) hu]
    simp only [hj]
    rw [mul_max_of_nonneg _ _ hd.le, mul_max_of_nonneg _ _ hd.le, max_sub_sub_right,
      sub_add_eq_add_sub, max_sub_sub_right]
    congr 2
    ring

end TetrominoDeposition.Mix.Bridge
