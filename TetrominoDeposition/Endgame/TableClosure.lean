/-
Le Chen. Assembly of the exchange table, proof. One clock space, one choice of the numbers,
one good set and one table serve the price identity (X02), the full mass (X05) and the uniform
exchange (X12). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TableTarget
public import TetrominoDeposition.Endgame.Table.Scale
public import TetrominoDeposition.Endgame.Table.Good
public import TetrominoDeposition.Shells.LineData
public import TetrominoDeposition.Exchange.PriceTableClosure
public import TetrominoDeposition.Exchange.CutsClosure
public import TetrominoDeposition.Exchange.WitnessClosure
public import TetrominoDeposition.Exchange.CommonSiteClosure
public import TetrominoDeposition.Exchange.TimesClosure
public import TetrominoDeposition.Exchange.UniformClosure
public import TetrominoDeposition.Exchange.Radii.Reads
public import TetrominoDeposition.Cell.FixedMomentsClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Endgame

open Cell Exchange Shells

/-- The assembly: the table of X01 at one choice of ρ, ζ, g and one good set. -/
theorem tableSupply : TableSupply := by
  intro x02 x09 x11 α hα h5 h6 S v cv ph
  have hα' : 0 < α := hα
  obtain ⟨fm,iw,ip⟩ := moments_weights.{0} α hα h5
  obtain ⟨ft,tp,dir,short⟩ := scale_inputs.{0} α hα fm ip h6 cv ph
  -- the clock space of X11, the line inputs there and on films
  obtain ⟨μ,hμ,N,B,R⟩ := Radii.readsSupply α hα'
  have L := line_data hα cv ph fm ft tp dir short μ N B R.clocks
  have films : ∀ (ρ : Measure Cell.Chord.Film) [IsProbabilityMeasure ρ],
      MarkedClocks α ρ Cell.Chord.frames Cell.Chord.flags →
      Selected.Common (ρ.prod ρ) (Prod.map (Cell.stored Cell.Chord.frames Cell.Chord.flags)
        (Cell.stored Cell.Chord.frames Cell.Chord.flags)) S := fun ρ _ hm =>
    (line_data hα cv ph fm ft tp dir short ρ _ _ hm).common
  have e : Cell.velocity μ N (Cell.marks ∘ B) = v := cv Clock μ N B R.clocks
  subst e
  have ms : Measurable (Cell.stored N B) := Cell.stored_meas R.clocks
  have law : (μ.prod μ).map (Prod.map (Cell.stored N B) (Cell.stored N B)) =
      (μ.map (Cell.stored N B)).prod (μ.map (Cell.stored N B)) :=
    (Measure.map_prod_map μ μ ms ms).symm
  have lines := x09 α hα' Clock μ N B R.clocks S ph L.slab L.gain
  simp only [law] at lines
  -- the numbers: ρ₀ of X11, the power b of X04, then η, ζ, the good set and the gap
  obtain ⟨ρ,hρ,hρ',radii⟩ := x11 α hα' μ N B R S ph L.shells
    (L.diameter 2 1 (1/4) (by norm_num) le_rfl (by constructor <;> norm_num)).1 L.inside L.count
    lines
  obtain ⟨b,hb,wit⟩ := witnessSupply α hα' Clock μ N B R.clocks S ph L.ordinary
  have h2 : 0 < 1 - 2*S.b := by have := ph.b_lt; linarith
  obtain ⟨η,hη,e1,e2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ S.a ∧ η ≤ 1 - 2*S.b :=
    ⟨_,lt_min ph.a_pos h2,min_le_left _ _,min_le_right _ _⟩
  obtain ⟨ζ,hζ,z1,z2⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ ρ ∧ ζ ≤ 1/4 :=
    ⟨min ρ (1/4),lt_min hρ (by norm_num),min_le_left _ _,min_le_right _ _⟩
  obtain ⟨good,hG⟩ := good_exists μ N B α ζ R.clocks
  have p1 : 0 < η*ζ := mul_pos hη hζ
  have p2 : η*ζ ≤ η*ρ := mul_le_mul_of_nonneg_left z1 hη.le
  have p3 : η*ζ ≤ η*(1/4) := mul_le_mul_of_nonneg_left z2 hη.le
  obtain ⟨g,hg,g1,g2,g3⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ η/4 ∧ g ≤ η*ρ/16 ∧ g ≤ η*ζ/8 :=
    ⟨η*ζ/16,by positivity,by linarith,by linarith,by linarith⟩
  have hz : ζ < 1/2 := by linarith
  have hb₀ : b < b+1 := by linarith
  -- the family and its estimates
  obtain ⟨reg,tab⟩ := priceSampleSupply α (fun n => S.W n) ζ g Clock μ N B good R.clocks hG
  obtain ⟨prices,meet⟩ := x02 α hα (fixedMoments α) iw fm Clock μ N B good (fun n => S.W n) ζ g
    R.clocks hG
  obtain ⟨tails,moments,early⟩ := cutsSupply α hα' Clock μ N B R.clocks S ph L.ordinary L.shells
    L.count ζ g η good hζ hz hη e1 e2 hg.le g1 hG
  obtain ⟨grad,cap,w⟩ := wit ζ g η good hζ hz hη e1 e2 hg.le g1 hG
  obtain ⟨witness,paths⟩ := w tails
  have site := commonSiteSupply α hα' Clock μ N B R.clocks S ph films b ζ g η good hb hζ hz hη
    e1 e2 hg.le g1 g3 hG paths
  have rad := radii b (b+1) ρ ζ g η good hb hb₀ hρ le_rfl hζ z1 hη e1 e2 hg.le g2 g3 hG reg tails
    ⟨grad,paths⟩
  set F := priceFamily N B α (fun n => S.W n) ζ g good
  refine ⟨priceTable μ F (b+1),ρ,ζ,g,hρ,hζ,hg,prices ρ (b+1),?_,?_⟩
  · -- the full mass, at the discarded sets of the realization for ε = 1/2
    obtain ⟨-,-,-,-,bad,-,-,-,-,hD,-⟩ := rad (1/2) (by norm_num) (by norm_num)
    exact ((times b (b+1) hb hb₀ Clock μ F η hα α.2.2 hζ hz hη hg.le g1 reg meet tails moments
      early cap witness site).2 ρ hρ (by linarith) g2 bad hD).2 _ (tab ρ (b+1) bad)
  · exact uniformExchangeSupply b (b+1) hb hb₀ Clock μ F η hα α.2.2 hζ hz hη hg.le g1 reg meet
      tails moments early cap witness site ρ hρ hρ' g2 rad _ (tab ρ (b+1) _)

end TetrominoDeposition.Endgame
