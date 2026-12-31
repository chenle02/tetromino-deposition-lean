/-
Le Chen. The ratios of the physical scale in the form which the joins read.
-/
module

public import TetrominoDeposition.Shells.TiltedTarget
public import TetrominoDeposition.Cell.FirstWinner
public import TetrominoDeposition.Cell.PassageValue
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Tilted

open Variables (Scales)

lemma ratios {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) :
    Ring.Join.Ratios S.B S.t₀ S.a S.b S.R :=
  have h₀ : 0 < S.t₀ := zero_lt_one.trans_le h.t₀_ge
  ⟨h.t₀_ge,h.a_pos,h.ab,h.b_lt,h.R_ge,fun t ht => h.pos t (h₀.trans_le ht),
    h.mono.mono fun _ ht => h₀.trans_le ht,h.ratios⟩

end TetrominoDeposition.Shells.Tilted
