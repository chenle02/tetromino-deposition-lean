/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.FlatComparison.Scale
public import TetrominoDeposition.Sh.FlatComparison.Pair
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Shells Anchor Cuts Gaussian
open Shells.Variables (Scales)
universe u

open Cell Gaussian.FlatProof

/-- E:sh-mixed-3, uniformly over realizations of the clocks. -/
theorem _root_.TetrominoDeposition.Sh.anchorFlatMixed
    (ii : ∀ g : ℝ → ℝ, FlatComparison.Speed.{u} g → ∃ S : Scales, S.Physical g)
    (law : AnchorLaws.{u}) (q9 : AnchorSpatialMoments.{u})
    (hR : AnchorRightSite.{u}) (hB : AnchorCutMass.{u}) (hj : AnchorExchange.{u}) :
    AnchorFlatMixed.{u} := by
  intro g b hg hb
  obtain ⟨S,hS⟩ := ii g hg
  have hv : Cuts.Speed.{u} g := fun Ω _ P _ N hN t => congrFun (hg Ω P N hN) t
  obtain ⟨c₁,b₀,_,_,hc⟩ := hj.2 g S hv hS
  let ρ : ℝ := min (1/4) (c₁/3)
  let a := Cuts.eta S * ρ / 16
  obtain ⟨hr,he⟩ := hc
  have hz : ρ ∈ Ioo 0 (1/2) := ⟨hr.1.1,hr.1.2.trans_le (min_le_left _ _)⟩
  have ha : a ∈ Ioc 0 (Cuts.eta S * ρ / 8) := by
    have h : 0 < a := hr.2.2.1
    refine ⟨h,?_⟩
    unfold a at *
    linarith only [h]
  obtain ⟨σ,C,hσ,hC,hevent⟩ := FlatComparison.compare hR hB hv hS hz ha he
  obtain ⟨_,_,A,_,_,_,hA,hf,_⟩ := q9.1
  let K : ℕ → ℝ := fun p => A p ^ (p : ℝ)
  obtain ⟨Cosc, hCosc, hosc⟩ := spatialOscillation.{u}.1 K 2 (by norm_num)
  have hrpow2 (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by norm_num
  have hosq : OscSq.{u} K Cosc := by
    constructor
    · intro Ω _ P _ prof hsp n y hn
      have hm := (hosc Ω P prof hsp n hn y).2.1
      simpa only [hrpow2, sq_abs] using hm
    · intro Ω _ P _ prof hsp n y hn
      have hm := (hosc Ω P prof hsp n hn y).2.2
      simpa only [hrpow2, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] using hm
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 ((schedule hb hS).and ((large hb).eventually hevent))
  let D := C + Cosc + 1
  refine ⟨a,ρ,σ,ha.1,hz.1,hz.2,hσ,D,max 1 m₀,by unfold D; positivity,le_max_left _ _,?_⟩
  intro m hm s n d T
  have hm1 := (max_le_iff.mp hm).1
  obtain ⟨⟨hs,hb',hlo,hhi,h2⟩,hctrl⟩ := hm₀ m (max_le_iff.mp hm).2
  have h2mn : 2*m ≤ n := h2
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hw : S.W n = b n ^ 2 := by change S.B n ^ 2 = _; rw [match_scale hb hS hn']
  have hd : 1 ≤ d := Nat.ceil_pos.mpr (by positivity)
  have hgap : (n:ℝ)^(-a) * S.W n / 4 ≤ d := by
    apply le_trans _ (Nat.le_ceil _)
    have hu : S.W n ≤ 2*m := hhi
    nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n:ℝ)^(-a)),
      show 0 ≤ (n:ℝ)^(-a)*m by positivity]
  refine ⟨hs,hb',hw ▸ (show (m:ℝ) ≤ S.W n from hlo),hw ▸ (show S.W n ≤ 2*m from hhi),?_,?_⟩
  · have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    exact hmn.trans (le_mul_of_one_le_left hn'.le (by unfold D; linarith))
  intro Ω _ P _ N hN F k _ hkm I hi hsub f hnrm X
  have ht : 0 < T := Real.toNNReal_pos.mpr (by positivity)
  have hsp := spatial hA law hN T (fun q hq j hj => hf q hq j hj Ω P N hN T ht)
  obtain ⟨hint,hbound⟩ := pair law hN hosq hsp (hctrl Ω P N hN) (by positivity)
    hm1 h2mn ha.1 hlo hd hgap hkm hi hsub hnrm
  refine ⟨hint,hbound.trans ?_⟩
  calc (m:ℝ) * (C * (n:ℝ)^(-σ)) + Cosc * m * √((d:ℝ)/m)
      ≤ m * (D * (n:ℝ)^(-σ)) + D * m * √((d:ℝ)/m) := by
        have hcd : C ≤ D := by unfold D; linarith
        have hod : Cosc ≤ D := by unfold D; linarith
        gcongr
    _ = D * m * ((n:ℝ)^(-σ) + √((d:ℝ)/m)) := by ring

end TetrominoDeposition.Sh.FlatComparison
