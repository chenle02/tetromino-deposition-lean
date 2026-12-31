/-
Le Chen. T:sh-order, I10c. P:sh-bar-count III.1, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofSlab
public import TetrominoDeposition.Sh.UprightConnectionsProofLong

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Shells
universe w

namespace Upright.Joins

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits}
  {S : Variables.Scales} {g : ℝ → ℝ}

theorem oneScale (paths : UprightPaths.{w}) (h : MarkedClocks 1 P N M)
    (hp : S.Physical g) (hd : Choices.{w} 1 (4*g 0) S.B) :
    OneScale.{w} (g 0) S := by
  intro D hD
  obtain ⟨C,k,hC,hk,hb⟩ := inward_windows (by norm_num) h (ratios hp) hd hD
  refine ⟨C,k,hC,hk,?_⟩
  intro e z u t hu ht hCt
  have ht₀ := (zero_lt_one.trans_le hp.t₀_ge).trans_le ht
  have htB := hp.pos t ht₀
  have prob := hb z u t.toNNReal e hu (by rwa [Real.coe_toNNReal t ht₀.le])
  rw [Real.coe_toNNReal t ht₀.le] at prob
  let G : Requests := fun s r x y =>
    (e : ℝ) ≤ s ∧ (r : ℝ) ≤ e + D*t ∧ t/2 ≤ (r : ℝ)-s ∧ (r : ℝ)-s ≤ 2*t ∧
    |(x : ℝ)-z| ≤ D * S.W t ∧ |(y : ℝ)-z| ≤ D * S.W t
  have fit : Fits G e (D*t) := by
    rintro s r x y ⟨hs,hr,hlo,_⟩
    exact ⟨NNReal.coe_le_coe.mp hs,NNReal.coe_lt_coe.mp (by linarith),hr⟩
  refine slab paths h (K := C * S.B t * u^k) (v := g 0) fit prob ?_ ?_
  · rintro ω hw s r x y ⟨hs,hr,h₁,h₂,hx,hy⟩
    exact (hw s r x y hs hr h₁ h₂ hx hy).2
  · rintro n _ join a b x y ⟨hab,ha,hb'⟩ hlo hhi hx hy
    have he : 0 ≤ (e:ℝ) := e.coe_nonneg
    have hs : ((-time b).toNNReal : ℝ) = -time b := Real.coe_toNNReal _ (by linarith)
    have hr : ((-time a).toNNReal : ℝ) = -time a := Real.coe_toNNReal _ (by linarith)
    apply relax (by positivity)
    refine join (-time b).toNNReal (-time a).toNNReal x y ?_ a b hab
      (by rw [hr,neg_neg]) (by rw [hs,neg_neg])
    unfold G
    rw [hs,hr]
    exact ⟨by linarith,by linarith,by linarith,by linarith,hx,hy⟩

theorem twoBins (paths : UprightPaths.{w}) (h : MarkedClocks 1 P N M)
    (hp : S.Physical g) (hd : Choices.{w} 1 (4*g 0) S.B) :
    TwoBins.{w} (g 0) S := by
  intro D hD
  obtain ⟨C,c,ν,r₁,hC,hc,hν,hb⟩ := inward_bins (by norm_num) h (ratios hp) hd hD
  refine ⟨C,c,ν,max S.t₀ r₁,hC,hc,hν,le_max_left _ _,?_⟩
  intro e r L z₁ z₂ hr hL hz
  have hr₀ := (zero_lt_one.trans_le hp.t₀_ge).trans_le ((le_max_left _ _).trans hr)
  have hrB := hp.pos r hr₀
  have hL₀ := zero_lt_one.trans_le hL
  -- The mesh lemma labels its centres in increasing physical time.
  have prob := hb r L e z₂ z₁ ((le_max_right _ _).trans hr) hL
    (by rw [abs_sub_comm]; exact hz)
  let G : Requests := fun s t x y =>
    s = e ∧ (t : ℝ) = e + L*r ∧ |(x : ℝ)-z₁| ≤ S.W r ∧ |(y : ℝ)-z₂| ≤ S.W r
  have fit : Fits G e (L*r) := by
    rintro s t x y ⟨rfl,ht,_⟩
    exact ⟨le_rfl,NNReal.coe_lt_coe.mp (by linarith [mul_pos hL₀ hr₀]),ht.le⟩
  refine slab paths h (K := C * L * S.B r) (v := g 0) fit prob ?_ ?_
  · rintro ω hw s t x y ⟨rfl,ht,hx,hy⟩
    exact hw t x y ht hx hy
  · intro n _ join a b x y hab ha hb' hx hy
    have ht := Real.coe_toNNReal ((e : ℝ)+L*r) (by positivity)
    exact relax (by positivity) (join e ((e:ℝ)+L*r).toNNReal x y ⟨rfl,ht,hx,hy⟩
      a b hab (by rwa [ht]) hb')

end Upright.Joins

/-- Both assertions use one instance of the I9b choices on the same
physical scale. The sample used to obtain the constants is internal. -/
theorem uprightConnections : UprightConnections.{w} := by
  intro paths g S hp hd
  obtain ⟨Ω,m,P,hP,N,M,h⟩ := Cell.bits_exist.{w} 1
  have hc := Upright.Joins.choices hp hd
  exact ⟨Upright.Joins.oneScale paths h hp hc,Upright.Joins.twoBins paths h hp hc⟩

end TetrominoDeposition.Sh
