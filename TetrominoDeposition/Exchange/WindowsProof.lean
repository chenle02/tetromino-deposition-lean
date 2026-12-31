/-
Le Chen. First statement. Proof of L:tt-windows. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WindowsMeeting

@[expose] public section

namespace TetrominoDeposition.Exchange

/-- Lemma L:tt-windows: X^L and Y agree in the two systems. -/
theorem windowsSupply : WindowsSupply := by
  intro s s' hs hs' L V hL hu hu1 hu2 hw hw1 hw2 hc hc' hq ha ⟨H,hH⟩
  choose A hA using ha
  have h : Windows.Match s s' V L A H :=
    ⟨hs,hs',hL,⟨hu,hu1,hu2⟩,⟨hw,hw1,hw2⟩,hc,hc',hq,hA,hH⟩
  exact ⟨h.capped,h.meeting⟩

end TetrominoDeposition.Exchange
