/-
Le Chen. Transfer the lower estimate from the chosen representative. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.SlabCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

/-- The representative and its ordinary bounds work on every
subinterval in this shell, including intervals chosen from a path. -/
def Exhibits (F : Shape) (I : Band) (v ε T γ E M : ℝ) (X : AxisZ) :=
  RegularAxis X ∧ Clear I X ∧
    ∃ Y, RegularAxis Y ∧ Clear I Y ∧ Matches I M X Y ∧ Single F I v ε T γ E M Y

lemma exhibits (s : S.Physical V) (f : F.Valid S V B₀)
    (hm : 1 ≤ m) (hN : 1 ≤ decayPower S * (N:ℝ)) (hρ : 0 < ρ)
    (hZ : 1 ≤ Z) (hslow : slow m N ρ) (hC : 1 ≤ C) (he : 0 ≤ ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j T A, Scope S j N T A →
      ∀ E : ℝ, L*S.B T*A ≤ E → 2*F.slope+2 ≤ E*toll T (decayPower S) 0 ^ 2 →
      ∀ I X, span I ≤ A^N*T → Windows S v F ε C m I (allowance ρ Z I j) X →
        Exhibits F I v ε T (decayPower S) E (A^N*S.W T) X := by
  obtain ⟨L,hL,h⟩ := paid_cover s hm hN hρ hZ hslow hC
  refine ⟨L,hL,?_⟩
  intro j T A c E hE h0 I X hi hw
  obtain ⟨k,hk,hp⟩ := h _ _ _ c I hi
  obtain ⟨hx,cx,n,hn,h'⟩ := hw
  obtain ⟨Y,hy,cy,match',slab⟩ := h' k
  obtain ⟨ht,ha⟩ := c.nonneg s
  have hbp := s.pos _ ht
  have hE' : 0 ≤ E := le_trans (by have := zero_lt_one.trans_le hL; positivity) hE
  exact ⟨hx,cx,Y,hy,cy,(fun p hb => match' p (hb.trans hk)),
    paid_single s f (s.t₀_ge.trans c.ht) he hE' h0 ((hp n hn).more hE) slab⟩

lemma band_size (hr : 1 ≤ R)
    (h1 : left I ≤ time a) (h2 : time b ≤ right I) (hab : time a ≤ time b)
    (ha : -R ≤ time a) (hb : time b ≤ R) : span I ≤ R := by
  by_cases h : I.2 = 0
  · simpa [span,level,h,radius] using hr
  · cases hi : I.1
    · simp [right,hi,inner,h] at h2; linarith
    · simp [left,hi,inner,h] at h1; linarith

lemma exhibits_low (hr : 1 ≤ R)
    (h : ∀ I, span I ≤ R → Exhibits F I v ε T γ E M X) :
    LeafLower F T γ R M v ε E X := by
  intro I p hp hl hu hd h1 h2 ht hm
  have hab : time p.first < time p.last := sub_pos.mp hd
  obtain ⟨hx,cx,Y,hy,cy,he,single⟩ := h I (band_size hr hl hu hab.le h1 h2)
  have hp' := valid_match he hx hy cx cy hl hu hm hp
  have hprice := single p.first p.last hp.1 hp.2.1 hp.2.2.1 hl hu ht p.start p.finish
    (min_le_of_left_le (box_first hp hm))
  exact hprice.1 p ⟨⟨hp',rfl,rfl⟩,rfl,rfl⟩

end TetrominoDeposition.Shells.Variables
