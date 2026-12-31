/-
Le Chen. The exponential cost of a moving strip, given its independent translate. Book,
Chapter 16 (E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.DriftBound
public import TetrominoDeposition.Cell.PhysicalConfinement.DriftExponential
public import TetrominoDeposition.Cell.PhysicalConfinement.DriftFree
public import TetrominoDeposition.Cell.PhysicalConfinement.DriftParameters

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical

/-- No failure of strict drop is used here. All constants are chosen
before the clock space, and work at every sufficiently late age. -/
theorem stripCost_of.{u} (hc : StripCopies.{u}) : PhysicalStripCost.{u} := by
  intro hmod α ha v B hB hf hs hsp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hstrong,_⟩ := hmod α ha v B hB hf hs
  obtain ⟨C,t₀,hC,ht₀,hobj⟩ := hstrong 1 2 zero_lt_one (by norm_num)
  obtain ⟨t₁,A,a,hA,ha',hflat⟩ := hf.1
  obtain ⟨d,η,hd,hη,hshort⟩ := hs
  obtain ⟨p,t₂,hp,_,hlow⟩ := hshort 1 le_rfl
  obtain ⟨R,hR⟩ := hsp
  obtain ⟨F,hF,hOsc⟩ := spatialOscillation.{u}.1 R 1 le_rfl
  let c := d*p
  have hpos : 0 < c := mul_pos hd hp
  obtain ⟨K,ζ,hk,hζ,hζ',hsmall⟩ :=
    strip_parameters hpos hF (2*FixedVariance.weight A a)
  have hK := zero_lt_one.trans_le hk
  obtain ⟨θ,hθ,hθ',hθK,hr,hδ⟩ := strip_theta hpos hC hk
  obtain ⟨t₃,hwide⟩ := wide_strip hB.2.2.2.1 hζ
  let T := max (max t₀ t₁) (max t₂ t₃)
  refine ⟨K,ζ,θ,θ*c/8,1+C,T,hk,hζ,hζ',hθ,by positivity,hδ,by positivity,
    le_max_of_le_left (le_max_of_le_left ht₀),?_⟩
  intro Ω _ P _ N M hm w t ht b k
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h₁
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  have ht' := ht₀.trans h₀
  have htpos := zero_lt_one.trans_le ht'
  have hb : 0 < b := hB.1 t htpos
  have hw : 1 < ζ*b^2 := hwide t h₃
  obtain ⟨hv,_,htail⟩ := hflat Ω P N M hm
  have hstat := origin_stats hm (congrFun hv 0) hb hd hη hA ha'
    (hlow Ω P N M hm t h₂) (htail t h₁ t le_rfl)
  have ho := hOsc Ω P (PhysicalExcess.gridFlat N M t) (hR Ω P N M hm t ht')
  obtain ⟨Y,hY⟩ := hc α Ω P N M hm w t (v 0) b ζ K htpos hb hζ hw
  refine ⟨Y,fun z => ?_⟩
  obtain ⟨hy,hg,hi,he⟩ := hY z
  obtain ⟨hyi,hym⟩ := strip_mean_bound hm hb hK hw hpos hF hsmall hstat ho
    hy hg (hY (z+k)).2.1 hi he
  obtain ⟨H,hmH,hdom,hbudget⟩ := hobj Ω P N M hm z w t h₀
  have hpair := strip_exp_pair hθ hθ' hθK hK hC hr hy hyi hym hmH
    ((hdom.and hg).mono fun _ h => strip_under_free hζ' h.1 h.2) hbudget
  exact ⟨hy,hg,hi,he,hpair.1,H,hmH,hdom.mono (fun _ h => free_objective h),hpair.2⟩

end TetrominoDeposition.Cell.PhysicalConfinement
