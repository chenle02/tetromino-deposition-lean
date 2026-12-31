/-
Le Chen. Choose k before the record time and compare probabilities. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysFinish.Follow

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
namespace TetrominoDeposition.Speed.RaysFinish
open Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ν u h : ℝ}

lemma excludes (times : AffineTimes) (lists : ListCount) (barrier : ListBarrier.{v})
    (hh : 0 < h) (paths : Paths X u ν h) (hc : Cost X u ν h) (sl : Slabs X u ν) :
    False := by
  obtain ⟨nn,cc,un,ho,C,hC,hpaths⟩ := paths
  obtain ⟨hD,_,hscale,_,hrec⟩ := times _ nn cc un ho
  obtain ⟨ρ,c,lam,K,hρ,hc',hl,hsl⟩ := sl
  have ha : 0 < adjust C h := hC.trans_le (le_max_left _ _)
  obtain ⟨k,hk,hbar⟩ := barrier ρ (adjust C h) c lam K hρ ha hc' hl
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  let W := (k:ℝ)^((3:ℝ)/4)
  have hW : 1 ≤ W := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  have hv : 0 < C * W := mul_pos hC (zero_lt_one.trans_le hW)
  have hpieces := all_pieces hc k hk hv (show (0:ℝ) < 1/k by positivity)
  have hmany : Tendsto (fun t : ℝ => (k:ℝ)*t) atTop atTop := tendsto_id.const_mul_atTop hkp
  obtain ⟨T₀,hlate⟩ := eventually_atTop.1 ((hmany.eventually hpaths).and
    (hpieces.and (hsl.and (eventually_ge_atTop (0:ℝ)))))
  obtain ⟨s,hs,hs',he⟩ := hrec (T₀/(X.α:ℝ))
  let T := s * (X.α:ℝ)
  have heq : T / (X.α:ℝ) = s := mul_div_cancel_right₀ _ X.pos.ne'
  have hd : 1 ≤ D X u T := by unfold D; rw [heq]; exact hD s hs'
  have he' : D X u T = 1 + affineMean X.law X.N X.B (u/X.d) (T/(X.α:ℝ)) := by
    unfold D
    rw [heq]
    exact he
  have hr : C * D X u (k*T) ≤ C*W*D X u T := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    unfold D
    rw [mul_div_assoc,heq]
    exact hscale s hs' _ (by exact_mod_cast hk)
  obtain ⟨hwin,hsmall,hsup,hT⟩ := hlate T ((div_le_iff₀ X.pos).mp hs)
  obtain ⟨B,hm,hi,hmg,hav,hcover⟩ := hsup he' k hk
  have hb := hbar k le_rfl Ω X.law B hm hi hmg (fun i j => (hav i j).2)
  obtain ⟨E,_,hE,hroute⟩ := hwin 0 (.inl rfl)
  let U := ⋃ i : Fin k, breach X u ν h T (C*W+2) (1/k) (base k i.val T)
    ⌊(i.val:ℝ)*T*ν⌋
  let V := large ρ (adjust C h*W) B
  have hx : E ≤ᵐ[X.law] U ∪ V := by
    filter_upwards [X.kernel_search,hcover,hroute] with ω hg hcov hp
    intro hω
    by_cases hn : ω ∈ U
    · exact .inl hn
    have hwin := hp hω
    rw [add_zero] at hwin
    exact .inr (large_of_winner lists hk hh hd hW hρ hT hcov hn hg.1 hr hwin)
  have hu : X.law.real U ≤ 1/8 := hsmall (zero_lt_one.trans_le hd)
  have hv' : X.law.real V < 1/4 := hb
  have hle := hE.trans ((real_mono X hx).trans (measureReal_union_le U V))
  linarith only [hu,hv',hle]

end TetrominoDeposition.Speed.RaysFinish
