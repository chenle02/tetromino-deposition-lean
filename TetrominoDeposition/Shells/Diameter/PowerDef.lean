/-
Le Chen. Panel scales and the real radius of the improvement grid. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Bounds

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

def eta (S : Scales) (d : ℝ) := min (xi S d / 2) (S.a * (cutExponent S d / 4))

def numPanels (M d : ℝ) : ℕ := ⌊M^(d/6)⌋₊

def panelLength (M d s : ℝ) := s*M^(d/6)

def radius (S : Scales) (M d s : ℝ) :=
  M^(xi S d)*S.W (numPanels M d * panelLength M d s)

/-- The same large-M threshold works at every small scale s above the physical cutoff. -/
structure PowerBounds (S : Scales) (M d s D : ℝ) : Prop where
  one : 1 ≤ numPanels M d
  large : M^(d/6)/2 ≤ (numPanels M d:ℝ)
  long : s ≤ panelLength M d s
  span : numPanels M d * panelLength M d s ≤ s*M/2
  wide : 2*D*S.W (panelLength M d s) ≤ radius S M d s
  small : 6*radius S M d s ≤ M^d*S.W s
  range_le : M^(eta S d)*S.W (numPanels M d * panelLength M d s) ≤ radius S M d s
  cost_le : M^(eta S d)*S.B (numPanels M d * panelLength M d s) ≤
    numPanels M d*S.B (panelLength M d s)
  slack : 4*S.B s ≤ S.B (panelLength M d s)
  count : 8*(numPanels M d:ℝ)*radius S M d s/S.W (panelLength M d s) ≤ M^2
  tail : M^(cutExponent S d)*(8*(numPanels M d:ℝ)*radius S M d s/S.W (panelLength M d s)) ≤
    ((numPanels M d:ℝ)*M^(-cutExponent S d))^2

end TetrominoDeposition.Shells.Diameter
