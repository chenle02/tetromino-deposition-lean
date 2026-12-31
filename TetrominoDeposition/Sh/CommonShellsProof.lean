/-
Le Chen. Square IV.2. Common shell estimate for the original clocks. Book, Chapter 20. The
named input is the III.3 reduction to slab prices.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Sample
public import TetrominoDeposition.Sh.AnchorShells.Split

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Exchange Cuts AnchorShell
open Shells.Variables (Scales indices radius radius_pos mem_indices excess)

universe u

private lemma perform_tests {S : Scales} {g : ℝ → ℝ} {d : Data} {z : Cut} {n : Counts}
    {X : Cell.AxisZ} {r K L D C δ η H : ℝ}
    (hs : S.Physical g) (hr : 0 < r) (hk : 1 ≤ K) (hL : 1 ≤ L) (hη : 0 < η)
    (hn : good n) (hX : RegularAxis X) (h : View (origin d z) z.2 X n)
    (pa : ∀ o, Variables.Square.LongPaths X o (g 0) r (S.W r) (S.B r) 56 K L δ η (d.n^H))
    (pb : Variables.Square.Links X (g 0) r (S.W r) (S.B r) 56 D C) :
    CommonShell.Tests d n z S (g 0) r H K (L+1) D C δ η := by
  intro ready
  have hw := (hs.W_pos hr).le
  exact ⟨fun hl hu _ => transfer_split hn hX h hr hw hk hη hL ready pa hl hu,
    transfer_long hn hX h hr hw (hs.pos _ hr).le ready (pa none),transfer_short h pb⟩

/-- IV.2 on the original sample. The motion and probability constants
are fixed before the requested connection radius. -/
theorem commonShells (input : AnchorSlabCosts.{u}) : CommonShells.{u} := by
  intro g S hg hs d₁ d₂ H hd he _ K ε J hk hε hJ
  obtain ⟨Ω₀,_,P₀,_,N₀,_,h₀⟩ := Cell.bits_exist.{u} 1
  have hc : Clocks P₀ N₀ := h₀.1
  obtain ⟨ρ,U,G,e⟩ := Variables.Square.prepare input hg hs hc hd H
  obtain ⟨Z,L,hZ,hL,freq⟩ := original_frequency hc e.meas e.pos e.tail hd he hε hJ
  obtain ⟨T,σ,hS,hv,base,usable⟩ := e.paths Z hZ
  have hh : (1:ℝ) ≤ 56 := by norm_num
  obtain ⟨M,hM,move⟩ := Variables.Square.long_eventual base hd hh hk
  refine ⟨M+1,L,by linarith only [hM],hL,?_⟩
  intro D hD
  obtain ⟨C,hC,link⟩ := Variables.Square.links_eventual base hd hh hD
  refine ⟨C,hC,?_⟩
  intro η hη
  obtain ⟨δ,hδ,motion⟩ := move η hη
  obtain ⟨n₀,step⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((indices_eventually hd he).and (freq.and (link.and motion))))
  refine ⟨δ,n₀,hδ,(step n₀ le_rfl).1,?_⟩
  intro Ω _ P _ N hN d hn
  obtain ⟨h1,hne,hf,hb,ha⟩ := step d.n hn
  have full := e.full
  rw [halfLaw_eq hc hN] at hf full
  obtain ⟨F,hm,hprob,witness⟩ := original_exception hN d e.measurable
    (excess_measurable (r := ρ) (Z := Z) (d := d₁) (e := d₂) (n := d.n) (ε := ε) e.meas) full
  refine ⟨F,hm,fun z => (hprob z).trans hf,?_⟩
  intro z ω hω
  obtain ⟨hg',w,hw,hX,hclear,hG,hE⟩ := witness z ω hω
  refine ⟨hg',hne,?_⟩
  let I := indices d₁ d₂ d.n
  have he' : ((I.filter fun j => w ∉ Variables.good U ρ Z 1 j).card:ℝ) ≤ ε*I.card :=
    not_lt.mp hE
  apply le_trans _ he'
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hbad⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hj,fun hgood => hbad ?_⟩
  have hj' := ((mem_indices hd he h1 j).mp hj).1
  have act := usable j w hX hclear hG hgood
  have long := ha j hj' w.1 act
  have short := hb j hj' w.1 act
  rw [hS,hv] at long short
  exact perform_tests hs (radius_pos j) hk hM hη hg' hX hw long short

end TetrominoDeposition.Sh
