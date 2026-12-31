/- Le Chen. R2. Regular radii. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.RegularGrid
public import TetrominoDeposition.Sh.Refill.ShellLong
public import TetrominoDeposition.Sh.Refill.ShellLinks
public import TetrominoDeposition.Sh.Refill.FilledTail

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b : ℝ}

theorem regular_radii (hs : S.Physical g) (hρ : ρ ∈ Ioo 0 (1/2)) (hz : ζ ≤ 1)
    (hb : 0 < b) (ho : AnchorShell.Original.{u} S (g 0) ρ)
    (hf : AnchorShell.Filled.{u} S (g 0) ρ) : Regular.{u} S (g 0) ρ ζ b := by
  intro D₀ e J _ he hJ
  have he' := he.1
  have hJ' : 0 < J+6 := by linarith
  obtain ⟨Z,L,hZ,hL,hz'⟩ := ho (max 1 D₀) (e/2) (J+6) (le_max_left _ _) (half_pos he') hJ'
  let D := max 30 (max (Z+4) (D₀+4))
  have hD : 30 ≤ D := le_max_left _ _
  have hD₁ : 1 ≤ D := by linarith
  have hDz : Z+4 ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨C,hC,h₁⟩ := hz' D hD₁
  obtain ⟨A,K,hA,hK,hκ⟩ := filled_rate hρ hJ' he'
  obtain ⟨C',t,_,ht,h₂⟩ := hf D A hD₁ hA
  refine ⟨D,Z,C,max C C',hD,hZ,hDz,le_trans (le_max_right _ _) (le_max_right _ _),
    hC,le_max_left _ _,fun ε hε => ?_⟩
  obtain ⟨δ,l,hδ,_,h₃⟩ := h₁ ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((prepared hs hb hρ hz).and (nonempty_scales hρ))
  let M := max L K
  have hM := hL.trans_le (le_max_left L K)
  refine ⟨δ,6*((1+40/e)*M),max t (max l k),hδ,by unfold M; positivity,
    ht.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨hnt,hnl,hnk⟩ := (show t ≤ d.n ∧ l ≤ d.n ∧ k ≤ d.n by simpa only [max_le_iff] using hn)
  obtain ⟨F,hF,hF',hgood⟩ := h₃ Ω P N hN d hnl
  obtain ⟨hp,hI⟩ := hk _ hnk
  have hn₀ := hd.1.1
  have hpos := zero_lt_one.trans_le hn₀
  have hscale : 0 ≤ d.n^(-(J+6)) := by positivity
  refine grid (K := M) (J := J) hN hd hz he' hM ?_
  intro z _
  let a := snapped z
  obtain ⟨B,hB,hB',hfill⟩ := h₂ Ω P N hN d hnt a
  let G := {ω | (a,ω) ∈ F}ᶜ
  have hm : MeasurableSet G := (measurable_prodMk_left hF).compl
  have hg : P.real Gᶜ ≤ M*d.n^(-(J+6)) := by
    rw [show Gᶜ = {ω | (a,ω) ∈ F} by simp [G]]
    exact (hF' _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hscale)
  have htail := ((exp_count (e := e/40) hB hA hB').trans (hκ _ hn₀)).trans
    (mul_le_mul_of_nonneg_right (show K ≤ M from le_max_right _ _) hscale)
  refine regular_origin (S := S) (ρ := ρ) (d := d) (z := z) (D₀ := D₀) (D := D)
    (C₁ := Z) (C₂ := C) (C₃ := max C C') (δ := δ) (ε := ε) (v := g 0) (b₀ := b)
    he' hI hm hg (fun ω hω => (hgood a ω hω).1) hB htail ?_
  intro ω hω o hbulk horig _
  obtain ⟨haz,HU,ho'⟩ := to_origin horig
  apply (hgood a ω hω).2.mono
  intro j hj hor p hw
  obtain ⟨hr,hW,hL',ht₀,ht₁,hready⟩ := hp d rfl hd o hbulk j hj
  have hr' : 0 < radius j := Variables.radius_pos _
  have hy : AnchorShell.Ready d a (radius j) := by unfold a; rw [haz];exact hready _ HU
  obtain ⟨_,hl,hshort⟩ := hor hy
  have heq : boxAt d S D o (radius j) = boxAt d S D a (radius j) := same_box ho'
  rw [← heq] at hshort
  unfold a at hl
  rw [haz] at hl
  have hcap : cap b d.n ≤ S.B (radius j) := by linarith [hs.pos _ hr']
  have h₄ := original_of_long (D := D) HU hr hW hcap ht₀ ht₁ hw hl
  refine ⟨h₄,(pass_of_short h₄ hr' hW hDz hshort).1,fun y hy' => ?_⟩
  have h₅ := hfill j hj hy ω y hy'
  dsimp only at h₅
  rw [← heq] at h₅
  refine ⟨h₅.1,h₅.2.1,fun n hn' => ?_⟩
  exact pass_mono (le_max_right _ _) (hs.pos _ hr').le (hs.W_pos hr').le
    (pass_of_short h₄ hr' hW hDz (h₅.2.2 n hn'))

end TetrominoDeposition.Sh.Refill
