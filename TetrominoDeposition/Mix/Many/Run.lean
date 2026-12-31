/-
Le Chen. Proof of L:mix-many: one application of the argument, for one
separation w. Off one event few radii fail at any cut with two witnesses. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutMeetingsTarget
public import TetrominoDeposition.Mix.Many.Early
public import TetrominoDeposition.Mix.Many.Ready
import TetrominoDeposition.Mix.CutSizes
import TetrominoDeposition.Mix.Many.Fail
import TetrominoDeposition.Exchange.OptionsMany
import TetrominoDeposition.Exchange.OptionsBadCut
import TetrominoDeposition.Exchange.CutsOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.Many

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Shells
open Shells.Variables (radius indices)

universe v

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

open scoped Classical in
/-- Few radii fail at the cut o, in some field with the clocks of ω on the slab. -/
def FewFail (hor : ℕ → ℝ) (A : ℝ → ℝ) (n : ℕ) (l : Ordered.Offers) (ρ ε D₀ ξ w : ℝ) (o : Cut)
    (ω : S) : Prop :=
  ∃ Y, Shifted (X.N ω) (X.B ω) (hor n).toNNReal Y ∧
    (((indices (1-ρ/2) (1-ρ/4) n).filter fun j => FailsAt l (hor n) (radius j/X.α)
      (A (radius j)^2) (A (radius j)/X.d) D₀ ξ w o.1 o.2 Y).card : ℝ) ≤
        ε * (indices (1-ρ/2) (1-ρ/4) n).card

lemma shifted_of_seen {N : ℝ} (hN : 0 ≤ N) {Y : AxisZ} {w : S × S}
    (h : SeenFrom (-N) 0 Y (film X w)) : Shifted (X.N w.2) (X.B w.2) N.toNNReal Y := by
  intro t ht i e
  have k := h (t+N) i e
  rw [add_neg_cancel_right,add_zero] at k
  rw [Real.coe_toNNReal _ hN]
  refine k.symm.trans ?_
  simp only [Launch,ite_eq_right ht.not_gt]
  rfl

/-- The mesh points of the cuts of the bulk which have room. -/
def bulkCentres (A : ℝ → ℝ) (n : ℕ) (H : ℝ) (j : ℕ) : Finset (ℤ × ℤ) :=
  open scoped Classical in
  ((cutOrigins X n).image (meshPoint X A (radius j))).filter fun a =>
    Count.Room H (6*(radius j/X.α)) (countAt (radius j/X.α) (A (radius j)^2) a)

lemma bulk_centre {A : ℝ → ℝ} {n j : ℕ} {H : ℝ} {o : Cut} (hr : 16 ≤ radius j)
    (h0 : 0 ≤ X.α * o.1) (h1 : X.α * o.1 ≤ (n:ℝ)^2) (h2 : |(o.2:ℝ)| ≤ (n:ℝ)^4)
    (h3 : 60*(radius j/X.α) ≤ o.1) (h4 : o.1 + 60*(radius j/X.α) ≤ H) :
    meshPoint X A (radius j) o ∈ bulkCentres X A n H j := by
  classical
  have hs : 0 < radius j/X.α := div_pos (by linarith) X.pos
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_,cutOrigin_mem X h0 h1 h2,?_⟩,?_⟩
  · have e : (X.α:ℝ) * (cutOrigin X o).1 = (⌊(X.α:ℝ) * o.1⌋:ℝ) := mul_div_cancel₀ _ X.pos.ne'
    unfold meshPoint
    rw [e,Int.floor_intCast]
    rfl
  · obtain ⟨h5,h6⟩ := abs_le.mp (mesh_close X hr o)
    refine ⟨by linarith,?_,?_⟩
    · change 0 ≤ gridTime (radius j/X.α) (meshPoint X A (radius j) o) - 3*(radius j/X.α) - _
      rw [point_time]
      linarith
    · change gridTime (radius j/X.α) (meshPoint X A (radius j) o) - 3*(radius j/X.α) + _ ≤ H
      rw [point_time]
      linarith

end OneDiagram

/-- The measure of a set of samples, from the pairs whose second sample is in it. -/
lemma second_le {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {F : Set S} {W : Set (S × S)} (h : ∀ᵐ w ∂P.prod P, w.2 ∈ F → w ∈ W) : P F ≤ (P.prod P) W := by
  have e : (P.prod P) (univ ×ˢ F) = P F := by rw [Measure.prod_prod,measure_univ,one_mul]
  rw [← e]
  refine measure_mono_ae ?_
  filter_upwards [h] with w hw hm
  exact hw hm.2

/-- **One run.** The slack ξ comes after ε and w. The power κ and the threshold n₀ come last, and
before the diagram, the horizon, the list and the offers. -/
theorem one_run (hs : UniformScale.{v}) (hin : UniformInside.{v})
    (hcount : UniformMeetingCount.{v}) (hrad : UniformCutRadii.{v}) (hrej : CutRejoin.{v})
    {a b R t₀ : ℝ} (hR : PowerRatioWith.{v} a b R t₀) {ρ ζ D₀ ε w : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1/2) (hζ : 0 < ζ) (hζρ : ζ ≤ ρ) (hD₀ : 1 ≤ D₀) (hε : 0 < ε) (hε' : ε < 1)
    (hw : 0 < w) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∃ (κ K : ℝ) (n₀ : ℕ), 0 < κ ∧ 0 < K ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (A : ℝ → ℝ),
        ScaleFrom X t₀ A → ∀ n : ℕ, n₀ ≤ n → X.α * hor n = (n : ℝ) ^ (1 + ζ) →
          ∀ g ∈ Icc 0 (gapPower a b * min (ρ/16) (ζ/8)), ∀ l : Ordered.Offers,
            CutLists 4 (1/4) n (A n ^ 2) g l →
              ∃ E : Set S, MeasurableSet E ∧
                X.law E ≤ ENNReal.ofReal ((n:ℝ)^(-1:ℝ)) + ENNReal.ofReal (K * (n:ℝ)^(-κ)) ∧
                ∀ ω ∉ E, Graphical.good (X.N ω) → ∀ o ∈ stickyBulk X hor n ρ,
                  PathsAt (X.N ω) (X.B ω) (hor n) l o (cutSlack X n) →
                    FewFail X hor A n l ρ ε D₀ ξ w o ω := by
  classical
  obtain ⟨B,B',hB,hB',hrad⟩ := hrad a b R t₀ hR ρ ζ D₀ (ε/2) 1 hρ hρ' hζ hζρ hD₀ (by linarith)
    (by linarith) one_pos
  obtain ⟨δ,n₁,hδ,-,hrad⟩ := hrad (w/40) (by linarith)
  have hD : 24 ≤ cylinderRadius D₀ B := le_trans (by norm_num) (le_max_left _ _)
  have hC : 10 ≤ 20*(1+B+B') := by linarith
  obtain ⟨G,r₁,hG,hmod⟩ := uniform_model hs hR hin hcount hC hD (δ := 1-ρ/2) (e := 1-ρ/4)
    (by linarith) (by linarith)
  obtain ⟨ξ,hξ,hξ1,hmod⟩ := hmod (ε/2) (w/20) (by linarith) (by linarith)
  have hδ' : 0 < 24/δ := by positivity
  have hCξ : 0 < 20*(1+B+B')/ξ := div_pos (by linarith) hξ
  obtain ⟨d,hd,hfar⟩ := far_apart hR (1000 + 24/δ + 20*(1+B+B')/ξ + (20*(1+B+B')+2))
  obtain ⟨κ,K,n₂,hκ,hK,hmod⟩ := hmod d hd
  obtain ⟨c,q,s₀,hc,hq,-,hscale⟩ := hs
  obtain ⟨n₃,hlarge⟩ := large_size hρ hρ' hq hc (max (max 16 t₀) (max r₁ s₀)) 1
  obtain ⟨n₄,h60⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (show 0 < ρ/8 by linarith)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (60:ℝ))
  refine ⟨ξ,hξ,hξ1,κ,K,max (max n₁ n₂) (max n₃ n₄),hκ,hK,
    fun S _ X hor A hA n hn hhor g hg l hl => ?_⟩
  have := X.prob
  have ha := X.pos
  have hd0 : 0 < X.d := Real.sqrt_pos.mpr ha
  have hsize := hlarge n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn60 : (60:ℝ) ≤ (n:ℝ)^(ρ/8) := h60 n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by have := hsize.three; omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hH : 0 < hor n := by
    have : 0 < X.α * hor n := hhor ▸ Real.rpow_pos_of_pos hn0 _
    exact (pos_iff_pos_of_mul_pos this).mp ha
  set J := indices (1-ρ/2) (1-ρ/4) n
  -- the radii
  have rad : ∀ j ∈ J, 16 ≤ radius j ∧ t₀ ≤ radius j ∧ r₁ ≤ radius j ∧ s₀ ≤ radius j ∧
      (n:ℝ)^(1-ρ/2) ≤ radius j ∧ radius j ≤ (n:ℝ)^(1-ρ/4) := fun j hj => by
    obtain ⟨h1,h2⟩ := Exchange.Moments.index_radius hn1 (by linarith) hj
    have h3 := hsize.ages.trans h1
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h3,
      ((le_max_right _ _).trans (le_max_left _ _)).trans h3,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h3,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h3,h1,h2⟩
  have six : ∀ j ∈ J, A (radius j) ≤ A (6*radius j) ∧ A (6*radius j)^2 ≤ 6*A (radius j)^2 :=
    fun j hj => by
      obtain ⟨h1,h2,-⟩ := rad j hj
      exact ⟨scale_mono X (by linarith) (by linarith) (hA _ h2) (hA _ (by linarith)),
        wide_six hR hA h2⟩
  -- the bulk
  have bulk : ∀ t : ℝ, (n:ℝ)^(1-ρ/8) ≤ X.α*t → t ≤ hor n/2 →
      Sizes X A (20*(1+B+B')) (cylinderRadius D₀ B) δ ξ (cutSlack X n) (hor n) t d J := by
    intro t h1 h2
    refine ⟨fun j hj => ?_,six,fun j hj => ?_,fun j' hj' j hj hjj => ?_⟩
    · obtain ⟨g1,g2,-,g4,g5,-⟩ := rad j hj
      refine ⟨g1,(hA _ g2).1,div_le_div_of_nonneg_right ?_ hd0.le⟩
      refine hsize.slack.trans (le_trans ?_ ((hscale S X _ g4).2 _ (hA _ g2)).1)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) g5 hq.le) hc.le
    · have g6 := (rad j hj).2.2.2.2.2
      have e : (n:ℝ)^(1-ρ/8) = (n:ℝ)^(ρ/8) * (n:ℝ)^(1-ρ/4) := by
        rw [← Real.rpow_add hn0]
        congr 1
        ring
      have g7 : 60*radius j ≤ X.α*t := by
        refine le_trans ?_ h1
        rw [e]
        exact mul_le_mul hn60 g6 (by linarith [(rad j hj).1]) (by positivity)
      have g8 : 60*(radius j/X.α) ≤ t := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ ha).mpr (g7.trans_eq (mul_comm _ _))
      exact ⟨g8,by linarith⟩
    · obtain ⟨g1,g2⟩ := hfar S X A hA j' j (rad j' hj').2.1 hjj
      have p1 : 0 < radius j' := by linarith [(rad j' hj').1]
      have p2 : 1 ≤ A (radius j') := (hA _ (rad j' hj').2.1).1
      set k := 1000 + 24/δ + 20*(1+B+B')/ξ + (20*(1+B+B')+2)
      have k1 : 1000 ≤ k := by simp only [k]; linarith
      have k2 : 24/δ ≤ k := by simp only [k]; linarith
      have k3 : 20*(1+B+B')/ξ ≤ k := by simp only [k]; linarith
      have k4 : 20*(1+B+B')+2 ≤ k := by simp only [k]; linarith
      refine ⟨(mul_le_mul_of_nonneg_right k1 p1.le).trans g1,?_,?_,?_⟩
      · have := (mul_le_mul_of_nonneg_right k2 p1.le).trans g1
        rw [div_mul_eq_mul_div,div_le_iff₀ hδ] at this
        linarith
      · calc (20*(1+B+B')+2)*A (radius j')^2 ≤ k^2*A (radius j')^2 :=
              mul_le_mul_of_nonneg_right (k4.trans (by nlinarith)) (by positivity)
          _ = (k*A (radius j'))^2 := by ring
          _ ≤ A (radius j)^2 := pow_le_pow_left₀ (by positivity) g2 2
      · have := (mul_le_mul_of_nonneg_right k3 (zero_le_one.trans p2)).trans g2
        rw [div_mul_eq_mul_div,div_le_iff₀ hξ] at this
        linarith
  have centre : ∀ o ∈ stickyBulk X hor n ρ, ∀ j ∈ J,
      meshPoint X A (radius j) o ∈ bulkCentres X A n (hor n) j := by
    intro o ho j hj
    obtain ⟨h1,h2,h3⟩ := ho
    obtain ⟨h4,h5⟩ := (bulk o.1 h1 h2).room j hj
    refine bulk_centre X (rad j hj).1 ((Real.rpow_nonneg hn0.le _).trans h1) ?_ ?_ h4 h5
    · have g1 : X.α*o.1 ≤ X.α*hor n := mul_le_mul_of_nonneg_left (by linarith) ha.le
      rw [hhor] at g1
      refine g1.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1+ζ ≤ (2:ℝ))).trans_eq ?_)
      norm_cast
    · refine h3.trans_eq ?_
      norm_cast
  -- the tests and the exceptional set of fields
  have test : ∀ j ∈ J, Count.Tests (filmLaw X) (6*(radius j/X.α)) (A (6*radius j)^2) (1/10)
      (G S X (radius j)) := fun j hj => hG S X A hA _ (rad j hj).2.2.1
  obtain ⟨I,T,hm,hIT,hbad⟩ := hmod S X A hA n
    ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) (hor n) l (bulkCentres X A n (hor n))
    (Exchange.Many.reached_clocks X.clocks hH.le l)
    (fun j _ a ha => (Finset.mem_filter.mp ha).2)
  have hreg := hrad S X A hA hor n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) hhor g hg
    l hl
  obtain ⟨ψ,hψ,hseen,husual⟩ := old_field X (hor n)
  have hready := ready_ae X hH.le hD l (fun j hj => (six j hj).2) test husual
  have hlo := (husual _ (usual_still X ((n:ℝ)^(1-ρ/8)/X.α))).1
  have haxis := (husual _ (usual_axis X)).1
  set M : Set S := {ω | ¬ MostRegular X hor A n l ρ D₀ (ε/2) B B' (w/40) δ ω}
  set F : Set S := {ω | ω ∉ M ∧ Graphical.good (X.N ω) ∧ ∃ o ∈ stickyBulk X hor n ρ,
    PathsAt (X.N ω) (X.B ω) (hor n) l o (cutSlack X n) ∧ ¬ FewFail X hor A n l ρ ε D₀ ξ w o ω}
  have hF : X.law F ≤ ENNReal.ofReal (K*(n:ℝ)^(-κ)) := by
    refine (second_le ?_).trans ((preimage_le hψ _).trans hbad)
    filter_upwards [hseen,hready,hlo,haxis] with z z1 z2 z3 z4 ⟨hM,hgood,o,ho,hP,hfew⟩
    have hsh := shifted_of_seen X hH.le z1
    have hfew : ε*(J.card:ℝ) < ((J.filter fun j => FailsAt l (hor n) (radius j/X.α)
        (A (radius j)^2) (A (radius j)/X.d) D₀ ξ w o.1 o.2 (ψ z)).card : ℝ) :=
      not_le.mp fun k => hfew ⟨_,hsh,k⟩
    obtain ⟨h1,h2,h3⟩ := ho
    have ho0 : 0 < o.1 := by
      have : 0 < X.α*o.1 := (Real.rpow_pos_of_pos hn0 _).trans_le h1
      exact (pos_iff_pos_of_mul_pos this).mp ha
    obtain ⟨p,-,p1,p2,p3,p4⟩ := PathsAt.slab hgood hsh hH.le (by linarith) hP
    obtain ⟨t',t1,t2,-,t3,t4⟩ := good_time (lo := (n:ℝ)^(1-ρ/8)/X.α) (m := 1)
      (R := J.filter fun j => FailsAt l (hor n) (radius j/X.α)
        (A (radius j)^2) (A (radius j)/X.d) D₀ ξ w o.1 o.2 (ψ z))
      (r := fun j => radius j/X.α) (w := fun j => A (radius j)^2) (b := fun j => A (radius j)/X.d)
      ((div_le_iff₀ ha).mpr (h1.trans_eq (mul_comm _ _))) z3 ho0 (by linarith) one_pos
      (fun j hj => by
        have hj := (Finset.mem_filter.mp hj).1
        have g0 : 0 < radius j/X.α := div_pos (by linarith [(rad j hj).1]) ha
        obtain ⟨g1,g2⟩ := (bulk o.1 h1 h2).room j hj
        exact ⟨g0,by linarith,by linarith⟩) ⟨p1,p2,p3,p4⟩
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have t1' : (n:ℝ)^(1-ρ/8) ≤ X.α*t' := ((div_le_iff₀ ha).mp t1).trans_eq (mul_comm _ _)
    have ho' : ((t',o.2) : Cut) ∈ stickyBulk X hor n ρ := ⟨t1',t2.trans h2,h3⟩
    have hmost := not_not.mp hM (ψ z) z4.1 hsh (t',o.2) ho' p t3
    set Q := (J.filter fun j => FailsAt l (hor n) (radius j/X.α)
        (A (radius j)^2) (A (radius j)/X.d) D₀ ξ w o.1 o.2 (ψ z)).filter fun j =>
          RegularAt X (hor n) A D₀ B B' (w/40) δ (radius j) l (t',o.2) (ψ z) p
    refine ⟨Q,fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1,?_,?_⟩
    · have hsub : (J.filter fun j => FailsAt l (hor n) (radius j/X.α)
          (A (radius j)^2) (A (radius j)/X.d) D₀ ξ w o.1 o.2 (ψ z)) ⊆ Q ∪ J.filter fun j =>
            ¬ RegularAt X (hor n) A D₀ B B' (w/40) δ (radius j) l (t',o.2) (ψ z) p := by
        intro j hj
        by_cases k : RegularAt X (hor n) A D₀ B B' (w/40) δ (radius j) l (t',o.2) (ψ z) p
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj,k⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,k⟩)
      have hcard : (((J.filter fun j => FailsAt l (hor n) (radius j/X.α)
          (A (radius j)^2) (A (radius j)/X.d) D₀ ξ w o.1 o.2 (ψ z)).card : ℕ):ℝ) ≤
            Q.card + (J.filter fun j => ¬ RegularAt X (hor n) A D₀ B B' (w/40) δ (radius j) l
              (t',o.2) (ψ z) p).card := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hmost' : ((J.filter fun j => ¬ RegularAt X (hor n) A D₀ B B' (w/40) δ (radius j) l
        (t',o.2) (ψ z) p).card : ℝ) ≤ ε/2*J.card := by convert hmost
      linarith
    · exact chain_of_fails hrej X (o := (t',o.2)) hD₀ hB hB' hw hξ1 (bulk t' t1' (t2.trans h2)) test
        (centre _ ho') hm hIT z2 t3
        (fun j hj => (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)
        (fun j hj => (Finset.mem_filter.mp hj).2) (fun j hj => t4 j (Finset.mem_filter.mp hj).1)
  refine ⟨toMeasurable X.law (M ∪ F),measurableSet_toMeasurable _ _,?_,fun ω hω hgood o ho hP => ?_⟩
  · rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans (add_le_add ?_ hF)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hreg
  · by_contra hc
    have h1 : ω ∉ M ∪ F := fun k => hω (subset_toMeasurable _ _ k)
    exact h1 (.inr ⟨fun k => h1 (.inl k),hgood,o,ho,hP,hc⟩)

end TetrominoDeposition.Mix.Many
