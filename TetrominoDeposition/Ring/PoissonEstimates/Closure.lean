/-
Le Chen. Poisson estimates and stationary squared width at every match. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Early
public import TetrominoDeposition.Ring.PoissonEstimates.Late
public import TetrominoDeposition.Ring.PoissonEstimates.Widths
public import TetrominoDeposition.Ring.PoissonEstimates.Table
public import TetrominoDeposition.Ring.PoissonEstimates.Stationary

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical PoissonEstimates

theorem poissonEstimates.{u} : PoissonEstimates.{u} := by
  intro α ha
  refine ⟨(conditionalArray.{u} α ha).1,?_⟩
  intro B t₀ a b R F c hr hab hb hu hF hc C p hC hp δ t₁ q hδ hq
  let d : Data := ⟨α,ha,B,t₀,a,b,R,F,c,hr,hab,hb,hu,hF,hc,C,p,hC,hp,δ,t₁,q,hδ,hq⟩
  obtain ⟨S,ke,Ke,hS,hke,hKe,e⟩ := early.{u} d
  obtain ⟨n,kl,Kl,hn,hkl,_,l⟩ := late.{u} d
  obtain ⟨ε,hε,hε₁,small⟩ := small_time hr hke hKe
  obtain ⟨o,kw,Kw,_,hkw,_,w⟩ := wide.{u} d hε
  obtain ⟨m,hm⟩ := exists_nat_gt ((B S)^2)
  let k := min (ke/2) (min kl kw)
  let K := max k (max Ke (max Kl Kw))
  have hk : 0 < k := lt_min (half_pos hke) (lt_min hkl hkw)
  have hk' : k ≤ min kl kw := min_le_right _ _
  have hK : max Ke (max Kl Kw) ≤ K := le_max_right _ _
  have hK' := (le_max_right _ _).trans hK
  refine ⟨S,max n (max o m),k,K,hS,hn.trans (le_max_left _ _),hk,le_max_left _ _,?_⟩
  intro Ω _ P _ N M hm' _ hpen hj hshort L _ hL T ht he
  let v : Valid d P N M := ⟨hm',hpen,hj,hshort⟩
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  obtain ⟨hw,hmL⟩ := max_le_iff.mp hl'
  have hl₀ := hn.trans hl
  have hT := zero_lt_one.trans_le (hr.1.trans ht)
  have hA := hr.2.2.2.1 T ht
  have hst : S ≤ T := by
    by_contra! h
    have h' := pow_le_pow_left₀ hA.le (hr.2.2.2.2.1 ht hS h.le) 2
    exact hm.not_ge (((Nat.cast_le.mpr hmL).trans_eq he.symm).trans h')
  have tab (t : Time) (hts : S ≤ (t:ℝ)) : table P (flat L N M t) B T t k K := by
    have hbt := hr.2.2.2.1 t (hS.trans hts)
    refine one_table hT t.2 hA hbt he hε₁ hke hkw (min_le_left _ _)
      (hk'.trans (min_le_left _ _)) (hk'.trans (min_le_right _ _))
      ((le_max_left _ _).trans hK) ((le_max_left _ _).trans hK') ((le_max_right _ _).trans hK')
      (statistics hm' hl₀ t) ?_ (l Ω P N M v L hl T ht he t) ?_ (w Ω P N M v L hw T ht he t)
    · intro h
      have hW := (pow_le_pow_left₀ hbt.le (hr.2.2.2.2.1 (hS.trans hts) ht h) 2).trans_eq he
      exact ⟨hW,e Ω P N M v L hl₀ t hts hW⟩
    · intro h h'
      rw [← he]
      exact small T t (hS.trans hts) h h'
  exact ⟨hst,stationary hm' ha hl₀ tab,fun t => ⟨prefix_law hm' L t,tab t⟩⟩

end TetrominoDeposition.Ring
