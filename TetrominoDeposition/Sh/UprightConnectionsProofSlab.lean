/-
Le Chen. T:sh-order, I10c. One clock event for all probability spaces. P:sh-bar-count
III.1, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightConnectionsProofFaces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Joins

open Graphical Ring.Join Shells

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits}

omit [IsProbabilityMeasure P] in
lemma same_clocks {Ψ : Type w} [MeasurableSpace Ψ] {Q : Measure Ψ} [IsProbabilityMeasure Q]
    {L : Ψ → Counts} (hN : Clocks P N) (hL : Clocks Q L) : IdentDistrib L N Q P :=
  Cell.independent_family hL.2.2.1 hN.2.2.1 (fun _ => hL.1.eval) (fun _ => hN.1.eval)
    fun i => Cell.site_law hL hN i i

/-- Work on any single realized space with all marks true. Only the
measurable event on raw records is transferred. Regularity and the
marks are used almost surely on that space and do not enter the event. -/
lemma slab (paths : UprightPaths.{w}) (h : MarkedClocks 1 P N M)
    {G : Requests} {e : Time} {T v K err : ℝ} (fit : Fits G e T)
    {success : Ω → Prop} (prob : P.real {ω | ¬success ω} ≤ err)
    (routes : ∀ ω, success ω → ∀ s r x y, G s r x y →
      InnerConnection (N ω) (M ω) (4*v) s r x y K)
    {ok : Counts → Prop}
    (suffices_on : ∀ n, good n → (∀ s r x y, G s r x y →
      ∀ a b, Anchor.Span a b → time a = -(r : ℝ) → time b = -(s : ℝ) →
        connect v n a b x y (K/4)) → ok n) :
    SlabBound.{w} e T err ok := by
  refine ⟨event G v K,event_meas G v K,event_local fit v K,?_,?_⟩
  · intro Ψ _ Q _ L hL
    have hi := same_clocks (N := N) (P := P) h.1 hL
    have he : Q {ψ | L ψ ∉ event G v K} = P {ω | N ω ∉ event G v K} :=
      hi.measure_mem_eq (event_meas G v K).compl
    unfold Measure.real
    rw [he]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) prob
    filter_upwards [(Cell.endpoints h).2 rfl,(paths.search.2 Ω P N h.1).1] with ω hM hreg hbad
    intro hs
    apply hbad
    refine event_of_routes fit hreg.1.1 ?_
    have hm : M ω = full := funext hM
    rw [← hm]
    exact routes ω hs
  · intro n hn he
    exact suffices_on n hn fun s r x y hg a b hab ha hb =>
      event_connect paths hn he (fit s r x y hg).2.1 hg hab ha hb

lemma ratios {S : Variables.Scales} {g : ℝ → ℝ} (hp : S.Physical g) :
    Ratios S.B S.t₀ S.a S.b S.R := by
  have hpos : 0 < S.t₀ := zero_lt_one.trans_le hp.t₀_ge
  exact ⟨hp.t₀_ge,hp.a_pos,hp.ab,hp.b_lt,hp.R_ge,
    fun t ht => hp.pos _ (hpos.trans_le ht),
    hp.mono.mono (fun _ ht => hpos.trans_le ht),hp.ratios⟩

lemma relax {n : Counts} {v K : ℝ} {a b : Layer} {x y : ℤ}
    (hK : 0 ≤ K) (h : connect v n a b x y (K/4)) :
    connect v n a b x y K := by
  obtain ⟨p,hp,hx,hy,hc⟩ := h
  exact ⟨p,hp,hx,hy,by linarith⟩

end TetrominoDeposition.Sh.Upright.Joins
