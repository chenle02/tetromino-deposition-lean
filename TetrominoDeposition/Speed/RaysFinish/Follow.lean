/-
Le Chen. From the strip winner and the slab estimates to a followed list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysFinish.Pieces
public import TetrominoDeposition.Speed.RaysFinish.Sum

@[expose] public section
noncomputable section

open MeasureTheory Finset
namespace TetrominoDeposition.Speed.RaysFinish
open Graphical Cell Ages Rays

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {k : ℕ} {B : Fin k → ℤ → Ω → ℝ} {T u ν h C W ρ : ℝ}

def large (ρ V : ℝ) (B : Fin k → ℤ → Ω → ℝ) :=
  {ω | ∃ z : ℕ → ℝ, z 0 = 0 ∧
    (∑ i ∈ range (k-1), |z (i+1)-z i|) ≤ V ∧
    -V ≤ ∑ i : Fin k, B i (follow ρ z i) ω}

def covered (X : Diagram Ω) (u ν T ρ : ℝ) (B : Fin k → ℤ → Ω → ℝ) (ω : Ω) :=
  ∀ (i : Fin k) (j x y : ℤ) (q : ℝ),
    |(y:ℝ)-i.val*T*ν-ρ*j*D X u T| ≤ ρ*D X u T →
    X.HasScore (base k i.val T) T u x y ω q →
    q-T*X.speed u ≤ D X u T*B i j ω

lemma list_of_pieces (hl : ListCount) (hk : 1 ≤ k) (hh : 0 < h)
    (hd : 1 ≤ D X u T) (hw : 1 ≤ W) (hρ : 0 < ρ)
    (hs : covered X u ν T ρ B ω)
    (hn : ω ∉ ⋃ i : Fin k, breach X u ν h T (C*W+2) (1/k) (base k i.val T)
      ⌊(i.val:ℝ)*T*ν⌋)
    {b : ℝ} (hp : pieces X ω u ν T 0 (C*W*D X u T) k 0 b)
    (hb : -(C*W*D X u T) ≤ b - (k*T)*X.speed u) :
    ω ∈ large ρ (adjust C h * W) B := by
  obtain ⟨p,q,h0,hp,hq,hb'⟩ := hp
  let z := pos ν T (D X u T) p
  have hz : z 0 = 0 := by simp [z,pos,h0]
  have hlow : -(C*W*D X u T) ≤ (∑ i, q i) - k*(T*X.speed u) := by
    rw [← mul_assoc (k:ℝ) T]
    exact hb.trans (sub_le_sub hb' le_rfl)
  have hd' := zero_lt_one.trans_le hd
  refine ⟨z,hz,variation hk hd' hh hw _ hlow ?_,sum_follow hd' hw _ hlow ?_⟩
  · exact fun i => breach_piece hd p hp i (fun h => hn (Set.mem_iUnion.mpr ⟨i,h⟩)) (hq i)
  · obtain ⟨_,_,hf,_⟩ := hl ρ hρ
    exact fun i => hs i _ _ _ _ (close_centre hd' p i.val _ (hf z hz i.val)) (hq i)

lemma large_of_winner (hl : ListCount) (hk : 1 ≤ k) (hh : 0 < h)
    (hd : 1 ≤ D X u T) (hw : 1 ≤ W) (hρ : 0 < ρ) (ht : 0 ≤ T)
    (hs : covered X u ν T ρ B ω)
    (hn : ω ∉ ⋃ i : Fin k, breach X u ν h T (C*W+2) (1/k) (base k i.val T)
      ⌊(i.val:ℝ)*T*ν⌋)
    (hg : good (X.N ω)) {R : ℝ} (hr : R ≤ C*W*D X u T)
    (hp : inStrip X u ν (k*T) R R 0 true ω) :
    ω ∈ large ρ (adjust C h * W) B := by
  obtain ⟨cs,x,y,q,hq,h0,hb,hc⟩ := hp
  obtain rfl := (h0 rfl).1
  have ha : around X ω ν (k*T) 0 (C*W*D X u T) 0 x q cs := by
    intro s hs z l e a b h1 h2 h3 h4
    have hu := (hc s hs z l e a b h1 h2 h3 h4).trans hr
    simpa only [Int.cast_zero] using hu
  exact list_of_pieces hl hk hh hd hw hρ hs hn (split hg u ht k hq ha)
    ((neg_le_neg hr).trans hb)

end TetrominoDeposition.Speed.RaysFinish
