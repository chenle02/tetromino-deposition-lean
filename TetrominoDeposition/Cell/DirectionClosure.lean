module

public import TetrominoDeposition.Cell.DirectionMeans
public import TetrominoDeposition.Cell.DirectionGrowth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

open Direction

/-- L:tt-directions, upstream of the power ratios. The rule takes the
extreme near-optimal inputs. Reflection reverses this rule, so the
auxiliary uniform may be ignored even in the presence of ties. -/
theorem conditionalDirections.{w} : ConditionalDirections.{w} := by
  intro α ha S v hinv hg hpath hbound
  obtain ⟨η,A,he,hA,test⟩ := hpath
  obtain ⟨t₀,C,c,hC,hc,bounds⟩ := hbound
  obtain ⟨p⟩ := allocate hC hc he A
  obtain ⟨t₁,large⟩ := p.large α ha S.B hg t₀
  let d := min (p.D/p.J * (η/4)) (c/2 / (5+3*p.loss))
  have hd : 0 < d := by
    have hj := p.jp
    have hl := p.lp
    have hp := p.dp
    unfold d
    positivity
  refine ⟨d,2*C + Real.exp c + 1,t₁,hd,by positivity,?_⟩
  intro t ht
  obtain ⟨ht₀,htp,hα,hb,h₁,h₂⟩ := large t ht
  have hb' := zero_lt_one.trans_le hb
  let a := p.loss * S.B t
  refine ⟨fun τ w => select t a τ w.1,
    fun τ => (meas_select t a τ).comp measurable_fst,?_,?_⟩
  · intro τ x x' θ heq
    simp only [select,heq]
  intro Ω _ P _ N M U hp _ _
  obtain ⟨hv,hpen,hflat⟩ := bounds Ω P N M hp
  have hf := hflat t ht₀
  have hh : TestAt P N M v t η A (p.J / S.B t) (4*p.D*S.B t) := by
    have h := test Ω P N M hp t (p.J / S.B t) (4*p.D*S.B t) hα
      (mul_pos (Real.sqrt_pos.2 ha) (div_pos p.jp hb')) h₁ h₂
    rw [hv] at h
    exact h
  have hhigh := fail_third p hp hv htp ht₀ hb' (hinv _ htp) hpen hf hh
  have hx : Exceptions P N M (v 0) S.B t C c :=
    fun u hu y => bad_bound hp hpen ht₀ hu (hf t le_rfl u hu) y
  have hprice := priced hp hx hC hc hb' p.lp hd (min_le_right _ _)
  constructor
  · filter_upwards [search_event hp.1] with ω hw
    exact fun τ => (selected hw.1 hw.2 (marks (M ω)) t (mul_pos p.lp hb').le τ).actual
  intro τ
  exact ⟨(hprice τ).1,signed_mean p hp hx hb hhigh
    (fun σ => (hprice σ).1) (min_le_left _ _) τ,(hprice τ).2⟩

/-- The same selector at the physical scales used by the joins. -/
theorem physicalDirections.{w} : PhysicalDirections.{w} := by
  intro α ha S v h
  exact conditionalDirections α ha S v h.inverse (grows h)

end TetrominoDeposition.Cell
