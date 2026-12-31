/-
Le Chen. L:mix-a61: `SharedLaunchSupply`. The number k of panels is
chosen from the four uniform bounds. The choice of the level, the insertion and the test of
the input are those of the fixed fraction, with the width A² and the score unit A / d as
numbers. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SharedLaunch.Gain
import TetrominoDeposition.Mix.SharedLaunch.Width
import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Shells.LineData
import TetrominoDeposition.Endgame.Table.Scale
import TetrominoDeposition.Endgame.TtOrderThreeClosure
import TetrominoDeposition.Cell.PowerUsesClosure
import TetrominoDeposition.Cell.Edge.Proof
import TetrominoDeposition.Shells.Common.Proof
import TetrominoDeposition.Shells.Common.LevelProof
import TetrominoDeposition.Shells.Common.ScaleProof
import TetrominoDeposition.Shells.Common.DrawProof
import TetrominoDeposition.Shells.Free.Proof
import TetrominoDeposition.Shells.Insertion.Proof
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.SharedLaunch

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Common Shells.Insertion
open FreeScores (flat speed₀)

universe v

lemma film_square {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) = filmLaw X := by
  have := X.prob
  exact Measure.map_prod_map X.law X.law (Cell.stored_meas X.clocks) (Cell.stored_meas X.clocks)

/-- The reader of the bands and, for each diagram, the rules for the added launches. -/
theorem film_rules : ∃ read : Reader, Extraction read ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∃ k : Request → Rule,
      (∀ b : Band, 0 < b.span → ∀ o : Origin,
        (filmLaw X).map (read b o) = localLaw (filmLaw X) read b) ∧
      (∀ q, Admissible (filmLaw X) read q → LocalChange (filmLaw X) read q (k q)) ∧
      ∀ q, Admissible (filmLaw X) read q →
        FiniteChanges (X.law.prod X.law) (film X) (filmLaw X) read k (single q) := by
  obtain ⟨read,hex,h⟩ := translatedInsertion.{v}
  refine ⟨read,hex,fun S _ X => ?_⟩
  have := X.prob
  obtain ⟨hl,k,hk,hf⟩ := h X.α X.pos S X.law X.N X.B X.clocks
  rw [film_square] at hl
  simp only [film_square] at hk hf
  exact ⟨k,hl,hk,fun q hq => hf Unit (single q) fun _ => hq⟩

/-- At a fixed fraction the diagram has the inputs of the library, at the scales of the library.
The bounds below do not use these scales. -/
theorem film_inputs {S : Type v} [MeasurableSpace S] (X : Diagram S) : ∃ T : Variables.Scales,
    T.Physical (Cell.velocity X.law X.N (Cell.marks ∘ X.B)) ∧
    Diameter.ConfinedGain (filmLaw X) T (speed₀ X) ∧
    Shells.Interior.Costs (X.law.prod X.law) (film X) T
      (Cell.velocity X.law X.N (Cell.marks ∘ X.B)) ∧
    Free.Estimate (filmLaw X) T (speed₀ X) := by
  have := X.prob
  have hα' : 0 < X.α := X.pos
  have band := Cell.savingBand Cell.Edge.edgeChord.{v} X.α X.pos
  have zero := Cell.zeroSlopeSaving Cell.Edge.edgeChord.{v} X.α X.pos
  obtain ⟨fm,-,ip⟩ := Endgame.moments_weights X.α X.pos band
  obtain ⟨v,B,-,-,T,cv,-,-,ph,-⟩ := Endgame.common_scale X.α X.pos fm ip zero
  obtain ⟨ft,-,dir,short⟩ := Endgame.scale_inputs X.α X.pos fm ip zero cv ph
  have hm := X.clocks
  have e : Cell.velocity X.law X.N (Cell.marks ∘ X.B) = v := cv S X.law X.N X.B hm
  subst e
  have slab := Costs.costSupply lineInput axisShift Ring.joins Cell.scoreDeficit historyJoin
    Tilted.tilted Diameter.physicalBins Dual.dualStanding Dual.deterministicDual X.α X.pos _ cv T
    ph ft dir S X.law X.N X.B hm
  have inner := slab.interior hm ph
  have clock := clockLawSupply axisShift X.α S X.law X.N X.B hm
  have bins : Diameter.Bins (X.law.prod X.law) (film X) T (speed₀ X) := by
    obtain ⟨-,t₀,C,c,hC,hc,h⟩ := ft
    exact Diameter.physicalBins lineInput X.α hα' S X.law X.N X.B hm T _ ph t₀ C c hC hc
      (h S X.law X.N X.B hm).1
  obtain ⟨-,gain,-⟩ := gainSupply X.α hα' S X.law X.N X.B hm T ph inner bins
    (Repeat.repeatSupply X.α hα' S X.law X.N X.B hm T ph inner) short
  have hfree := Free.conditionalFreeTimes lineInput X.α hα' S X.law X.N X.B hm T ph
    ((film_square X).symm ▸ clock) bins inner
  exact ⟨T,ph,gain,inner,film_square X ▸ hfree⟩

private lemma short (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-(C+1)*k) ≤ δ * Real.exp (-C*k) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (-Real.log δ))] with k hk
  rw [show -(C+1)*k = -(k:ℝ) + -C*k by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (Real.le_log_iff_exp_le hd).mp (by linarith only [hk])

/-- **L:mix-a61**, the second half of the unit D4. The cost bounds are not needed. -/
theorem shared_launch_supply : SharedLaunchSupply.{v} := by
  intro hs hr _ hbox hfree
  obtain ⟨read,hex,hrules⟩ := film_rules.{v}
  choose k hk using hrules
  refine ⟨read,k,hex,fun m ξ hm hξ => ?_⟩
  let δ := min 1 (ξ/4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have he : 2*δ ≤ ξ/2 := by linarith only [show δ ≤ ξ/4 from min_le_right _ _]
  obtain ⟨C₀,t₁,hC₀,ht₁,hreach⟩ := uniform_reach hbox
  obtain ⟨C,d,hC,hd,s₀,hs₀,hlim⟩ := uniform_limits hfree (C₀+1)
  obtain ⟨M,s₁,hM,hs₁,htail⟩ := uniform_start hfree (show 0 < δ/20000 by positivity)
  obtain ⟨n,hn,hlim,hreach,hsh,hlev⟩ := ((eventually_ge_atTop (1:ℕ)).and (hlim.and
    ((hreach d hd).and ((short C₀ hδ).and
      (choose_level hC₀ hM hd hm hδ (min_le_left _ _)))))).exists
  have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn1
  have hd₀ : 0 < d := two_pos.trans_le hd
  have hq : 1 < d*n := by nlinarith
  obtain ⟨r₀,hr₀,hage⟩ := panel_age hs hr (max s₀ t₁) hq
  obtain ⟨r₁,hr₁,hbig⟩ := Interior.large_scale hs 2
  let K := max 1 (max (C*Real.sqrt ((n:ℝ)/d)) (Real.exp (C₀*n)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : K⁻¹ ≤ Real.exp (-C₀*n) := by
    rw [neg_mul,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,max r₀ (max s₁ r₁),hK1,hr₀.trans (le_max_left _ _),fun S _ X r A hrr hA => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.1 hrr
  obtain ⟨h2,h3⟩ := max_le_iff.1 h2
  obtain ⟨s,B,hsT,hs',hB,hAB,hqs⟩ := hage S X r A h1 hA
  obtain ⟨hsa,hsb⟩ := max_le_iff.1 hsT
  have hα : (0:ℝ) < X.α := X.pos
  have hx := X.d_pos
  have hA₀ : 0 < A := zero_lt_one.trans_le hA.1
  have hB₀ : 0 < B := zero_lt_one.trans_le hB.1
  have hr' : 0 < r := zero_lt_one.trans_le (hr₀.trans h1)
  have hW : 4 ≤ A^2 := by nlinarith [hbig S X r A h3 hA]
  -- the width and the score unit of the panels
  have eW : d*n*B^2 = A^2 := by rw [hAB,mul_pow,Real.sq_sqrt (by positivity)]
  have eB : n*B = Real.sqrt ((n:ℝ)/d)*A := by
    rw [hAB,← mul_assoc,← Real.sqrt_mul (by positivity),
      show (n:ℝ)/d*(d*n) = n^2 by field_simp,Real.sqrt_sq hn₀.le]
  have eS : (n:ℝ)*(X.d⁻¹*B) = Real.sqrt ((n:ℝ)/d)*(X.d⁻¹*A) := by
    rw [mul_left_comm,eB,mul_left_comm]
  have eb : (n:ℝ)*(s / X.α) = n*s/X.α := (mul_div_assoc _ _ _).symm
  have eL : C*n*(X.d⁻¹*B) = X.d⁻¹*(C*(n*B)) := by ring
  have hU : 0 < X.d⁻¹*A := mul_pos (inv_pos.2 hx) hA₀
  have hb : 0 < n*s/(X.α:ℝ) := by positivity
  have hbr : n*s ≤ r/2 := by nlinarith [mul_pos hn₀ hs']
  have hbr' : n*s/(X.α:ℝ) ≤ r/X.α/2 := by
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hbr hα.le
  have hbr2 : n*s/(X.α:ℝ) ≤ r/X.α := div_le_div_of_nonneg_right (by linarith) hα.le
  refine ⟨n*s,C*(n*B),by positivity,hbr,?_,fun u y => ?_⟩
  · rw [eB,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hA₀.le
  -- the library's supply at the fraction of X
  have := X.prob
  have := film_prob X
  obtain ⟨T,ph,gain,inner,free⟩ := film_inputs X
  let D : Supply (S × S) := {
    P := X.law.prod X.law, prob := inferInstance, f := film X, μ := filmLaw X
    probμ := inferInstance, pres := FreeScores.film_preserving X
    reg := FreeScores.film_regular X
    cut := fun _ hY => film_cut hY
    v := Cell.velocity X.law X.N (Cell.marks ∘ X.B), speed := FreeScores.speed_nonneg X
    S := T, physical := ph, clocks := film_clocks X, gain := gain, costs := inner, free := free
    uses := film_square X ▸ (Transfers.conditionalTransfers Cell.certificateComparison
      lineInput X.α X.pos S X.law X.N X.B X.clocks).2 }
  obtain ⟨hl,hch,hfix⟩ := hk S X
  have R : Rules D read (k S X) := ⟨hex,Shells.Interior.quiet_line X.clocks,hl,hch,hfix⟩
  obtain ⟨h,g1,g2,g3⟩ := choose_at D (b := n*s/X.α) (W := A^2) (B := X.d⁻¹*A) (m := m)
    (C := M) (A := C₀) (d := d) (δ := δ) (ξ := ξ) (u := u) (y := y) (K := K)
    (L := X.d⁻¹*(C*(n*B))) (k := n) hlev hb hW hU hm hδ he
    (by rw [← eS]; positivity)
    (by rw [← eS,← eL,mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC) hM hK
    (fun E hE => htail S X r A h2 hA _ u y hbr2 E hE)
    (fun E hE => by
      have := hreach S X s B hsb hB u y E
      rw [eb,eW,eS] at this
      exact this hE)
    (by
      have := hlim S X s B hsa hB u y
      rw [eb,eW,eL] at this
      exact this.trans hsh)
  have eh : X.d⁻¹*(X.d*h) = h := inv_mul_cancel_left₀ hx.ne' _
  refine ⟨X.d*h,?_,?_,?_⟩
  · calc 2*m*A = X.d*(2*m*(X.d⁻¹*A)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left g1 hx.le
  · calc X.d*h ≤ X.d*(X.d⁻¹*(C*(n*B))) := mul_le_mul_of_nonneg_left g2 hx.le
      _ = _ := mul_inv_cancel_left₀ hx.ne' _
  · rw [eh]
    exact change_at (D := D) R hb hbr' hW hm hU hK1 g1 g2 g3

end TetrominoDeposition.Mix.SharedLaunch
