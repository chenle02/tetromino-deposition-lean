/-
Le Chen. Square IV.2. Specialize the common original-clock result to the two dyadic exponents
and the rounded connection box. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Mesh
public import TetrominoDeposition.Sh.CommonShellsProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (Scales indices mem_indices radius radius_pos earlier)
open Cell (AxisZ Copies)

variable {S : Scales} {d : Data} {z : Cut} {m : Counts} {a : Layer}
  {g : ℝ → ℝ} {v r ρ K Z D C δ η L W B : ℝ}

universe u

lemma whole_window (h : Ready d z r) (hr : 0 < r)
    (test : CommonShell.Long d m z v W B r K Z δ η) :
    Long d m z v W B r K Z δ η := by
  intro A hA p hp
  rintro ⟨c,hc,hx⟩
  obtain ⟨h1,h2⟩ := test A hA p hp
    ⟨c,window_of_ready h hr (by linarith only [hr]) hc,hx⟩
  exact ⟨fun _ ha => h1 _ (window_of_ready h hr le_rfl ha),
    fun _ _ ha hb => h2 _ _ (window_of_ready h hr le_rfl ha) (window_of_ready h hr le_rfl hb)⟩

lemma exponents (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    0 < 1-ρ/2 ∧ 1-ρ/2 < 1-ρ/4 ∧ 1-ρ/4 < 6 := by
  obtain ⟨h1,h2⟩ := hρ
  constructor
  · linarith
  constructor <;> linarith

theorem original_of_common (common : CommonShells.{u}) (hg : Cuts.Speed.{u} g)
    (hs : S.Physical g) (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) :
    Original.{u} S (g 0) ρ := by
  intro K ε J hk hε hJ
  obtain ⟨hd,he,hp⟩ := exponents hρ
  obtain ⟨Z,L,hZ,hL,test⟩ := common g S hg hs _ _ _ hd he hp K ε J hk hε hJ
  refine ⟨Z,L,hZ,hL,?_⟩
  intro D hD
  obtain ⟨C,hC,connect⟩ := test (D+2) (by linarith only [hD])
  refine ⟨C+1,by linarith only [hC],?_⟩
  intro η hη
  obtain ⟨δ,n₀,hδ,h₀,run⟩ := connect η hη
  obtain ⟨n₁,nice⟩ := eventually_atTop.mp (mesh_eventually hs hd)
  refine ⟨δ,max n₀ n₁,hδ,h₀.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  obtain ⟨F,hF,prob,ok⟩ := run Ω P N hN d hn₀
  refine ⟨F,hF,prob,?_⟩
  intro z ω hx
  obtain ⟨hg',hne,hcount⟩ := ok z ω hx
  refine ⟨hg',hne,le_trans ?_ hcount⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter] at hj ⊢
  obtain ⟨hj,hbad⟩ := hj
  refine ⟨hj,fun hgood => hbad ?_⟩
  have hj' := ((mem_indices hd he (h₀.trans hn₀) j).mp hj).1
  obtain ⟨hr,hw⟩ := nice d.n hn₁ j hj'
  intro ready
  obtain ⟨op,long,short⟩ := hgood (ready_common ready (radius_pos _))
  exact ⟨op ready.1 ready.2.1,whole_window ready (radius_pos _) long,
    rounded_short ready hr hw (hs.pos _ (radius_pos _)).le short⟩

end TetrominoDeposition.Sh.AnchorShell
