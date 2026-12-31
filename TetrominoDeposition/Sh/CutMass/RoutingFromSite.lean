/- Le Chen. B2–B4. Common site and all later cuts, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Motion.Comparison
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Routing

open CuttingPlanarity

variable {g : ℝ → ℝ} {S : Scales} {C₀ c₀ ζ κ ε : ℝ} {d : Data} {m : Counts}

/-- The exponent margin is uniform in a. -/
lemma radius_bound (hs : S.Physical g) (hζ : 0 < ζ)
    (hd : d.Allowed S C₀ c₀) (hl : d.LateRegime S ζ) (ht : S.t₀ ≤ d.n)
    (hc : C₀*S.R^2 ≤ d.n^(S.a*ζ/2)) :
    C₀*d.n^d.a*S.W d.n ≤ S.W ((d.T : ℝ)^(1-ζ/(2+2*ζ))) := by
  have hn := zero_lt_one.trans_le hd.1
  have hpos : 0 < 2+2*ζ := by linarith
  have eq : (d.T : ℝ)^(1-ζ/(2+2*ζ)) = d.n^(1+ζ/2) := by
    rw [hl.1, ← Real.rpow_mul hn.le]
    congr 1
    field_simp
    ring
  rw [eq]
  have hlt : d.n ≤ d.n^(1+ζ/2) := by
    exact (Real.rpow_one d.n).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hd.1 (by linarith))
  have hw := Early.width_ratio hs ht hlt
  rw [Real.rpow_add hn,Real.rpow_one,mul_div_cancel_left₀ _ hn.ne',
    ← Real.rpow_mul hn.le,show ζ/2*(2*S.a) = S.a*ζ by ring] at hw
  have he : d.a ≤ S.a*ζ/2 := by
    nlinarith [hl.2,show eta S ≤ S.a from min_le_left _ _,hs.a_pos]
  have hR := zero_lt_one.trans_le hs.R_ge
  have hw₀ : 0 ≤ S.W d.n := sq_nonneg _
  apply le_of_mul_le_mul_left _ (pow_pos hR 2)
  calc _ = (C₀*S.R^2)*d.n^d.a*S.W d.n := by ring
       _ ≤ d.n^(S.a*ζ/2)*d.n^(S.a*ζ/2)*S.W d.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc
            (Real.rpow_le_rpow_of_exponent_le hd.1 he) (by positivity) (by positivity)) hw₀
       _ = d.n^(S.a*ζ)*S.W d.n := by
          rw [← Real.rpow_add hn,show S.a*ζ/2 + S.a*ζ/2 = S.a*ζ by ring]
       _ ≤ _ := hw.trans_eq (by rw [Real.rpow_add hn, Real.rpow_one])

lemma starts (hd : d.Allowed S C₀ c₀) {R : ℝ} (hR : C₀*d.n^d.a*S.W d.n ≤ R) :
    ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ i, |(A.site i : ℝ)| ≤ R := by
  have hg (i : Fin d.A.size) : (d.j : ℝ) - d.A.site i ≤ R :=
    (hd.2.2.2.2.2 i).2.2.trans hR
  have hi (i : Fin d.A.size) : (d.A.site i : ℝ) ≤ d.j := by
    exact_mod_cast (hd.2.2.2.2.2 i).1.le
  have hj : (d.j : ℝ) ∈ Icc 0 R := by
    rcases hd.2.2.2.2.1 with h|⟨i,h⟩
    · have hR' : 0 ≤ R := (sub_nonneg.mpr (hi ⟨0,d.A.nonempty⟩)).trans (hg _)
      simp [h,hR']
    · have h₁ := hg i
      have h₂ := hi i
      rw [h,Int.cast_zero] at h₁ h₂
      exact ⟨h₂,by linarith⟩
  rintro A (rfl|hA) i
  · rw [abs_le]
    constructor <;> linarith [hj.1,hj.2,hg i,hi i]
  · rw [mem_singleton_iff] at hA
    subst A
    change |(d.j : ℝ)| ≤ R
    rw [abs_of_nonneg hj.1]; exact hj.2

lemma suffix {p : History} {a b c : Layer} (hp : path m (pre d.T) b p)
    (hc : c ∈ Icc a b) : (p.restrict a b).restrict c b = p.restrict c b := by
  have h := site_piece hp.1.2.2.2.1 hc
  have he : (p.restrict a b).steps.filter (fun x => decide (c < x.post ∧ x.post ≤ b)) =
      (p.restrict c b).steps := by
    simp only [History.restrict,List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : c < x.post
    · simp [hx,hc.1.trans_lt hx]
    · simp [hx]
  exact congrArg₂ (fun i l => History.mk c b i l) h he

lemma route (h : Supply.ThroughSite S d.T κ ε m)
    (hn : ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ i,
      |(A.site i : ℝ)| ≤ S.W ((d.T : ℝ)^(1-κ))) :
    Parts.Route d m ((d.T : ℝ)^ε) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,fun A hA => ⟨(hz A (hn A hA)).1,?_⟩⟩
  intro p hp
  obtain ⟨q,hq,hs,hc,hpay,_,he⟩ := (hz A (hn A hA)).2 p hp.1 hp.2
  refine ⟨q,hq,hs,hc,?_⟩
  intro t ht f
  let a := pre (d.T - (49*(d.T : ℝ)/100).toNNReal)
  let c := atLayer d t f
  have hf := (faces d t f).1
  have hca : c ∈ Icc a (post 0) := by
    have ht' : 49*(d.T : ℝ)/100 ≤ t := by linarith [ht.1,show 0 ≤ (d.T : ℝ) from d.T.2]
    have hle := (span_pre (tsub_le_tsub_left (Real.toNNReal_mono ht') d.T)).2.2.1
    refine ⟨?_,hf.2.2.2⟩
    cases f
    · exact hle
    · exact hle.trans (pre_le_post _)
  have hrest : q.restrict c (post 0) = p.restrict c (post 0) :=
    (suffix hq hca).symm.trans ((congrArg (fun r : History => r.restrict c (post 0)) he).trans
      (suffix hp.1 hca))
  refine ⟨congrArg History.start hrest,?_,hrest⟩
  rw [pay_split hp.1 (on_path hp.1 hf.2.1 ⟨hf.2.2.1,hf.2.2.2⟩),
    pay_split hq (on_path hq hf.2.1 ⟨hf.2.2.1,hf.2.2.2⟩),hrest] at hpay
  exact le_of_add_le_add_right hpay

end Routing

theorem routingFromSite : RoutingFromSite.{u} := by
  intro common g S hg hs C₀ c₀ _ _ ζ hζ
  have hz := hζ.1
  have hk : ζ/(2+2*ζ) ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by positivity,(div_lt_iff₀ (by positivity : 0 < 2+2*ζ)).mpr (by linarith)⟩
  obtain ⟨ε,γ,C,T₀,he,hγ,hC,_,h⟩ := common g S hg hs _ hk
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp ((tendsto_rpow_atTop
    (show 0 < S.a*ζ/2 by have := hs.a_pos; positivity)).eventually_ge_atTop (C₀*S.R^2))
  refine ⟨ε,γ,he,hγ,C,max S.t₀ (max T₀ n₀),hC,hs.t₀_ge.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd hl
  obtain ⟨ht,ht'⟩ := max_le_iff.mp hn
  obtain ⟨hT,hr⟩ := max_le_iff.mp ht'
  obtain ⟨E,hE,hP,hsite⟩ := h d.T (hT.trans hd.2.1) Ω P N hN
  have hrad := Routing.radius_bound hs hz hd hl ht (hn₀ _ hr)
  obtain ⟨F,hF,hf,hw⟩ := Motion.good_event hN hE hP
  refine ⟨F,hF,hf.trans (mul_le_mul_of_nonneg_left ?_ hC.le),
    fun ω hω => ⟨(hw ω hω).1,Routing.route (hsite ω (hw ω hω).2) (Routing.starts hd hrad)⟩⟩
  exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hd.1) hd.2.1 (by linarith)

end TetrominoDeposition.Sh.Cuts.Parts
