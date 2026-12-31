/- Le Chen. B2–B4. Strict labels, witness slack and exact cap, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Moments
public import TetrominoDeposition.Sh.CutMass.Grid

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

open Vacancy

variable {S : Scales} {C₀ c₀ C₅ R D : ℝ} {d : Data} {m : Counts} {o : Cut}

lemma horizon (hd : d.Allowed S C₀ c₀) : 0 < d.T :=
  show (0 : ℝ) < d.T from zero_lt_one.trans_le (hd.1.trans hd.2.1)

lemma separated (hd : d.Allowed S C₀ c₀) : Separated d.A d.right :=
  fun i _ => (hd.2.2.2.2.2 i).1

lemma face_eq (d : Data) {t : ℝ} (ht : 0 < t) : face d.T t.toNNReal = atLayer d t true := by
  rw [face, ite_eq_right (Real.toNNReal_pos.mpr ht).ne']
  rfl

lemma strictLabels (h : AnchorVacancyBounds) : StrictLabels S C₀ c₀ := by
  intro d hd m hm o ho
  have hx := h m hm d.T (horizon hd) d.A d.right (separated hd) o ho.1
  obtain ⟨l,r,hlr,hb⟩ := (hx.2.2.2.2 ho.2.2).2.1
  obtain ⟨b,hb'⟩ := exists_between hlr
  exact ⟨b,hb b hb'⟩

private lemma cap_eq {U : Rows} {z : ℤ} {a f L : ℝ}
    (hL₀ : 0 ≤ L) (hb : PriceBounds U z a f) (hr : reachVariation U ≤ L)
    (hp : 1 + 2*localVariation U z ≤ L)
    (hh : 1 + 2*localVariation U z + reachVariation U ≤ L) (b : ℝ) :
    cappedGain U a f L z b = gain U z b := by
  by_cases h : boundary U b z
  · let u := (U.A z).unbotD 0
    let w := (U.B (z+1)).unbotD 0 + b
    have hL : 0 ≤ excess U b z (missingLeft z u w) := le_max_right _ _
    have hR : 0 ≤ excess U b (z+1) (missingRight z u w) := le_max_right _ _
    have he : gain U z b =
        excess U b z (missingLeft z u w) + excess U b (z+1) (missingRight z u w) := by
      rw [gain, ite_eq_left h]
    have ht : gain U z b ≤ L := by
      rcases le_or_gt (gain U z b) 0 with h0|h0
      · exact h0.trans hL₀
      · exact (hb.2 b h0).2.1.trans hp
    by_cases h' : |b - (a-f)| ≤ L
    · have term (j : ℤ) (hj : j ∈ ({z,z+1} : Set ℤ)) (x : Missing)
          (hx : excess U b j x ≤ L) :
          cappedTerm U L (max a (f+b) - L) b j x = excess U b j x := by
        rw [cappedTerm, max_eq_left ((sub_le_sub_left hr _).trans (hb.1 b j hj))]
        exact min_eq_right hx
      rw [cappedGain, ite_eq_left ⟨h',h⟩, he]
      exact congrArg₂ (· + ·)
        (term z (by simp) _ ((le_add_of_nonneg_right hR).trans (he ▸ ht)))
        (term (z+1) (by simp) _ ((le_add_of_nonneg_left hL).trans (he ▸ ht)))
    · rw [cappedGain, ite_eq_right (fun h₁ => h' h₁.1)]
      refine le_antisymm (he.symm ▸ add_nonneg hL hR) (le_of_not_gt fun h0 => ?_)
      exact h' ((hb.2 b h0).2.2.2.2.trans hh)
  · simp [gain,cappedGain,h]

lemma throughMono {p : History} {A : Sources} {c : Layer} {i : ℤ} {s t : ℝ}
    (hp : Through m d.T A c i s p) (h : s ≤ t) : Through m d.T A c i t p := by
  obtain ⟨h₁,h₂,j,h₃,h₄,h₅,hl,hr⟩ := hp
  exact ⟨h₁,h₂,j,h₃,h₄,h₅,hl,hr.trans h⟩

lemma witnessAt (hx : AnchorVacancyBounds) (hd : d.Allowed S C₀ c₀)
    (hm : good m) (hc : d.Control m C₅ R) (hR : 1 ≤ R) (ho : d.contributes m o) :
    d.weight m o ≤ 16 * (R+2)^2 + 2 ∧
    Witnesses m d.T d.A d.right o (5*R+5) ∧
    ∀ L : ℝ, 5*R+5 ≤ L → capped m d.T d.A d.right o L = X m d.T d.A d.right o := by
  obtain ⟨hr,hb,hx',_,hw⟩ := hx m hm d.T (horizon hd) _ _ (separated hd) o ho.1
  obtain ⟨⟨u,_,hu,_⟩,hh,p,q,hp,hq,ha⟩ := hw ho.2.2
  obtain ⟨h₁,h₂⟩ := faces d o.1 true
  rw [← face_eq d ho.1.1] at h₁ h₂
  obtain ⟨hre,_,hgrad⟩ := hc _ h₁ h₂
  let U := atAge m d.T d.A d.right o.1
  have hz := hre o.2 (.inl (hu.trans_ne WithBot.coe_ne_bot))
  obtain ⟨i,hi,hei⟩ := hr.2.2.1.1
  have hv : 2 ≤ localVariation U o.2 ∧ localVariation U o.2 ≤ R+2 := by
    have hg : |height U o.2 - height U i| ≤ R :=
      hgrad _ _ (by linarith only [hz]) (by rw [abs_sub_comm]; omega)
    rw [abs_sub_comm, ← hei] at hg
    change localVariation U o.2 - 2 = |height U i - height U o.2| at hei
    rw [abs_sub_comm] at hei
    constructor
    · linarith only [hei, abs_nonneg (height U o.2 - height U i)]
    · change localVariation U o.2 - 2 ≤ R at hg
      linarith
  obtain ⟨j,hj,hej⟩ := hr.1.1
  obtain ⟨k,hk,hek⟩ := hr.2.2.2.1
  have hreach : reachVariation U ≤ R+2 := by
    have hk' : |(k : ℝ)| ≤ |(j : ℝ)| + 3 := by
      rw [← hej] at hk
      exact_mod_cast hk
    have hg : |height U k - height U (k+1)| ≤ R :=
      hgrad _ _ (by linarith only [hre j hj, hk']) (by rw [abs_le]; constructor <;> omega)
    rw [abs_sub_comm, ← hek] at hg
    change reachVariation U - 2 ≤ R at hg
    linarith
  have ht : 1 + 2*localVariation U o.2 + reachVariation U ≤ 5*R+5 := by linarith [hv.2]
  refine ⟨?_, ⟨hh,p,q,throughMono hp ht,throughMono hq ht,ha⟩, ?_⟩
  · have hy : Y m d.T d.A d.right o ≤ 2 := by unfold Y; split_ifs <;> norm_num
    refine add_le_add (hx'.trans ?_) hy
    change 16 * localVariation U o.2 ^ 2 ≤ _
    have := hv.1
    gcongr
    exact hv.2
  · intro L hL
    change (∫ b : ℝ, cappedGain U _ _ L o.2 b) = (∫ b : ℝ, gain U o.2 b)
    exact integral_congr_ae (.of_forall (cap_eq (by linarith : 0 ≤ L) hb (by linarith)
      (by linarith [hv.2]) (ht.trans hL)))

lemma throughNear {p : History} {A : Sources} {c : Layer} {i : ℤ} {s t : ℝ}
    (hp : Through m d.T A c i s p) (h : s ≤ t) : d.nearWinner m A t p := by
  obtain ⟨h₁,_,j,h₃,_,_,hl,hr⟩ := hp
  exact ⟨h₁,_,⟨j,h₃,rfl⟩,hl,hr.trans h⟩

lemma logThreshold (r : ℝ) : ∀ᶠ n : ℝ in atTop, r ≤ Real.log (2+n) :=
  (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)).eventually_ge_atTop r

lemma witnessBound {P₅ : ℝ} (hP : 0 < P₅) (hx : AnchorVacancyBounds)
    (hr : ∀ J : ℝ, 0 < J → Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
        ∀ ω ∈ E, good (N ω) ∧ Reached d (N ω) C₅)
    (hg : ∀ J : ℝ, 0 < J → Uniform.{u} S C₀ c₀ fun C Ω _ P N d =>
      ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ C * d.n ^ (-J) ∧
        ∀ ω ∈ E, good (N ω) ∧ ∀ c, Span (pre d.T) c → Span c (post 0) →
          let H := fun i => (continuation (N ω) c (post 0) i).unbotD 0
          ∀ i k : ℤ, |(i : ℝ)| ≤ C₅ * d.T + 5 → |i-k| ≤ 3 →
            |H i - H k| ≤ Real.log (2 + d.n) ^ P₅) :
    WitnessBound.{u} S C₀ c₀ C₅ P₅ := by
  intro J hJ
  obtain ⟨A,s,hA,hs,h₁⟩ := hr J hJ
  obtain ⟨B,t,hB,_,h₂⟩ := hg J hJ
  obtain ⟨r,hr⟩ := eventually_atTop.1 (logThreshold 1)
  refine ⟨A+B,max s (max t r),by positivity,hs.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  simp only [max_le_iff] at hn
  obtain ⟨E,hE,he,he'⟩ := h₁ Ω P N hN d hn.1 hd
  obtain ⟨F,hF,hf,hf'⟩ := h₂ Ω P N hN d hn.2.1 hd
  refine ⟨E ∩ F,hE.inter hF,combine he hf,?_⟩
  rintro ω ⟨h₃,h₄⟩
  obtain ⟨hm,hreach⟩ := he' ω h₃
  have hc : d.Control (N ω) C₅ (Real.log (2 + d.n) ^ P₅) := by
    intro c ha hb
    refine ⟨hreach _ ha hb,?_,(hf' ω h₄).2 _ ha hb⟩
    intro i
    obtain ⟨v,hv,_⟩ := cont_max hm hb i
    simp [height,Vacancy.rows,hv]
  exact ⟨hm,hc,fun _ ho => (witnessAt hx hd hm hc
    (Real.one_le_rpow (hr _ hn.2.2) hP.le) ho).2⟩

end TetrominoDeposition.Sh.Cuts.Parts
