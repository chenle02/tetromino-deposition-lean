/-
Le Chen. Square IV.2. Filled IV.2 on the original and fresh samples. The deterministic
connection statement holds for every filling, while the moment only counts failed radii.
Combine with the original estimate. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Original
public import TetrominoDeposition.Sh.AnchorShells.Family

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

open Shells.Variables (Clear pairLaw Readers)
universe u

lemma use_pass {U : Readers} {G : Set Copies} {ξ : ℝ} {j : ℕ} {n f : Counts}
    (hr : 1 ≤ radius j) (hw : 1 ≤ S.W (radius j)) (hb : 0 ≤ S.B (radius j))
    (ready : Ready d z (radius j))
    (pass : PassAt (boxAt d S D z (radius j)) (origin d z) z.2 G U ξ Z j n f)
    (links : ∀ w : Copies, RegularAxis w.1 → (∀ I, Clear I w.1) → w ∈ G →
      w ∈ Variables.good U ξ Z 1 j → Variables.Square.Links w.1 v (radius j)
        (S.W (radius j)) (S.B (radius j)) 56 (D+2) C) :
    let Q := boxAt d S D z (radius j)
    Q.Fresh n f ∧ (∃ m, Q.Filled n f m) ∧ ∀ m, Q.Filled n f m → Short Q m v (C+1) := by
  obtain ⟨w,⟨fresh,exists_fill,reg,quiet,views⟩,hg,ht⟩ := pass
  exact ⟨fresh,exists_fill,fun m hm => rounded_short ready hr hw hb
    (transfer_short (views m hm) (links w reg quiet hg ht))⟩

theorem filled_of_costs (input : AnchorSlabCosts.{u}) (hg : Cuts.Speed.{u} g)
    (hs : S.Physical g) (hρ : ρ ∈ Ioo (0:ℝ) (1/2)) : Filled.{u} S (g 0) ρ := by
  intro D A hD hA
  obtain ⟨hd,he,_⟩ := exponents hρ
  obtain ⟨Ω₀,_,P₀,_,N₀,_,h₀⟩ := Cell.bits_exist.{u} 1
  have hc : Clocks P₀ N₀ := h₀.1
  obtain ⟨ξ,U,G,e⟩ := Variables.Square.prepare input hg hs hc hd 6
  obtain ⟨Z,hZ,moment⟩ := filled_moment (marked hc) e.pos hA e.meas e.tail
  obtain ⟨T,σ,hS,hv,base,usable⟩ := e.paths Z hZ
  obtain ⟨C,hC,link⟩ := Variables.Square.links_eventual base hd
    (show (1:ℝ) ≤ 56 by norm_num) (show 1 ≤ D+2 by linarith only [hD])
  obtain ⟨n₀,go⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((mesh_eventually hs hd).and link))
  refine ⟨C+1,n₀,by linarith only [hC],(go n₀ le_rfl).1,?_⟩
  intro Ω _ P _ N hN d hn z
  obtain ⟨hn',mesh,run⟩ := go d.n hn
  let Q := fun j => boxAt d S D z (radius j)
  let s := origin d z
  let I := scales ρ d.n
  have hQ (j : ℕ) : 0 ≤ (Q j).r := (radius_pos j).le
  have full := e.full
  have bound : (∫⁻ w, failureExp A I (boxFailure Q s z.2 U ξ Z) w ∂threeLaw (halfLaw P₀ N₀)) ≤
      ENNReal.ofReal (Real.exp I.card) :=
    moment Z le_rfl (fun j => localLo s (Q j)) (fun j => localHi s (Q j))
      (fun j => localSites z.2 (Q j)) I
  rw [halfLaw_eq hc hN] at bound full
  obtain ⟨E,hm,hb,pass⟩ := box_family hN s z.2 Q hQ hA I full e.meas bound
  refine ⟨E,fun j _ => hm j,hb,?_⟩
  intro j hj ready ω y hgood
  have hj' := ((mem_indices hd he hn' j).mp hj).1
  obtain ⟨hr,hw⟩ := mesh j hj'
  refine use_pass hr hw (hs.pos _ (radius_pos j)).le ready (pass j (ω,y) hgood) ?_
  intro w hreg hquiet hwG hwU
  have hlink := run j hj' w.1 (usable j w hreg hquiet hwG hwU)
  rwa [hS,hv] at hlink

end TetrominoDeposition.Sh.AnchorShell

namespace TetrominoDeposition.Sh

universe u

/-- Both parts of IV.2 use the same III.3 slab estimate. -/
theorem anchorShells (input : AnchorSlabCosts.{u}) : AnchorShells.{u} := by
  intro g S hg hs ρ hρ
  exact ⟨AnchorShell.original_of_common (commonShells input) hg hs hρ,
    AnchorShell.filled_of_costs input hg hs hρ⟩

end TetrominoDeposition.Sh
