/-
Le Chen. The middle of the comparison through a prescribed site b of the windows, in the
clocks of l: the witness i from -r/2 to b at -hr, and from b at hr the witness A to r/2. The
two pieces next to the cut are left out, and the filling is crossed by a short return. Book,
Chapter 16, "A comparison through a specified site".
-/
module

public import TetrominoDeposition.Exchange.MatchCentre

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η : ℝ} {s : System} {q : Bool → History}
  {c : Bool → ℝ}

/-- The two pieces of the middle, in the clocks of l. With a return across [-hr,hr] of cost at
most ηB they cost what the offsets give, up to 6η+2τ. The site b is near the witnesses at
the times -hr and hr. -/
theorem through_site (hB : 0 < S.B r) (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
    {A Lb : ℝ} (hT : BoundedPaths s.axis none v r (S.W r) (S.B r) 8 K A Lb δ η)
    (hW : 2 ≤ δ * S.W r) (κ : ℝ) (i : Bool) {h' : ℝ} (h0 : 0 < h') (h1 : h' ≤ 1/16)
    (hd : h' ≤ δ) {b : ℤ} (hb : |(b:ℝ)| ≤ K * S.W r)
    (b0 : |((q i).site (before (-(h'*r))) : ℝ) - b| ≤ δ * S.W r)
    (b1 : |((q true).site (before (h'*r)) : ℝ) - b| ≤ δ * S.W r) :
    ∃ n₀ n₂ : History,
      Endpoints s.axis none (before (-(r/2))) (before (-(h'*r)))
        ((q i).site (before (-(r/2)))) b n₀ ∧
      Endpoints s.axis none (before (h'*r)) (before (r/2)) b
        ((q true).site (before (r/2))) n₂ ∧
      n₀.cost v + η * S.B r + n₂.cost v ≤
        (-lead (S.B r) κ (classCost s v i)
            (((q i).restrict (q i).first (before (-(r/2)))).cost v - c i) -
          aft v (S.B r) κ (q true) (r/2) + (6*η + 2*τ)) * S.B r := by
  have hm := centre_cost hB h hW κ i (x := r/2) (y := r/2) (by linarith [h.pos.1])
    (by linarith [h.pos.1]) (by linarith [h.pos.1]) (by linarith [h.pos.1])
  obtain ⟨hO,hw,hC,-,⟨hr,hW0,-,hδ,-⟩,-,-⟩ := h
  obtain ⟨r1,r2,-⟩ := hO.room
  have hc := CuttingPlanarity.cutting s.axis
  have k0 : 0 < h'*r := mul_pos h0 hr
  have k1 : h'*r ≤ 1/16*r := mul_le_mul_of_nonneg_right h1 hr.le
  have k2 : h'*r ≤ δ*r := mul_le_mul_of_nonneg_right hd hr.le
  have on {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) : (q J).On none (before x) :=
    run_on (hw.runs J).1 (by linarith) (by linarith)
  have near {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) (J : Bool) :
      |((q J).site (before x):ℝ)| ≤ K * S.W r :=
    hw.range J _ (on h1 h2 J) (abs_le.mpr ⟨h1,h2⟩)
  have nt {x : ℝ} (h1 : -(8*r) ≤ x) (h2 : x ≤ 8*r) : nearTime (8*r) (before x) :=
    abs_le.mpr ⟨h1,h2⟩
  have le {x y : ℝ} (h : x ≤ y) : before x ≤ before y := Interior.cyl_before h
  -- the short pieces next to the cut
  have short {x y : ℝ} (g1 : -(8*r) ≤ x) (g2 : x ≤ y) (g3 : y ≤ 8*r) (g4 : y - x ≤ δ*r)
      (J : Bool) : -(η * S.B r) ≤ ((q J).restrict (before x) (before y)).cost v := by
    have e := cut_endpoints hc (hw.runs J).1.1 (on g1 (g2.trans g3) J) (on (g1.trans g2) g3 J)
      (le g2)
    exact (hT _ e.1.1 (nt g1 (g2.trans g3)) (nt (g1.trans g2) g3)
      (.inl (near g1 (g2.trans g3) J))).2.1 g4
  have c0 := short (x := -(h'*r)) (y := 0) (by linarith) (by linarith) (by linarith)
    (by linarith) i
  have c1 := short (x := 0) (y := h'*r) (by linarith) (by linarith) (by linarith)
    (by linarith) true
  have e0 := cut_cost hc (hw.runs i).1.1 (on (x := -(r/2)) (by linarith) (by linarith) i)
    (on (x := -(h'*r)) (by linarith) (by linarith) i)
    (on (x := 0) (by linarith) (by linarith) i) (le (by linarith)) (le (by linarith)) v
  have e1 := cut_cost hc (hw.runs true).1.1 (on (x := 0) (by linarith) (by linarith) true)
    (on (x := h'*r) (by linarith) (by linarith) true)
    (on (x := r/2) (by linarith) (by linarith) true) (le (by linarith)) (le (by linarith)) v
  -- move the ends at -hr and hr to b
  have z (x : ℝ) : |time (before x) - time (before x)| ≤ δ*r := by
    rw [sub_self,abs_zero]; positivity
  have zs (x : ℤ) : |(x:ℝ) - x| ≤ δ * S.W r := by
    rw [sub_self,abs_zero]; positivity
  have g0 : 1/16*r ≤ time (before (-(h'*r))) - time (before (-(r/2))) := by
    change _ ≤ -(h'*r) - -(r/2)
    linarith
  have g1 : 1/16*r ≤ time (before (r/2)) - time (before (h'*r)) := by
    change _ ≤ r/2 - h'*r
    linarith
  have t0 := nt (x := -(r/2)) (by linarith) (by linarith)
  have t1 := nt (x := -(h'*r)) (by linarith) (by linarith)
  have t2 := nt (x := h'*r) (by linarith) (by linarith)
  have t3 := nt (x := r/2) (by linarith) (by linarith)
  have s0 := near (x := -(r/2)) (by linarith) (by linarith) i
  have s1 := near (x := -(h'*r)) (by linarith) (by linarith) i
  have s2 := near (x := h'*r) (by linarith) (by linarith) true
  have s3 := near (x := r/2) (by linarith) (by linarith) true
  obtain ⟨n₀,h3,c3⟩ := connect_near hC
    ⟨before_layer _ _,before_layer _ _,t0,t1,g0,s0,s1⟩
    ⟨before_layer _ _,before_layer _ _,t0,t1,g0,s0,hb⟩ (z _) (z _) (zs _) b0
    (cut_endpoints hc (hw.runs i).1.1 (on (by linarith) (by linarith) i)
      (on (by linarith) (by linarith) i) (le (by linarith)))
  obtain ⟨n₂,h4,c4⟩ := connect_near hC
    ⟨before_layer _ _,before_layer _ _,t2,t3,g1,s2,s3⟩
    ⟨before_layer _ _,before_layer _ _,t2,t3,g1,hb,s3⟩ (z _) (z _) b1 (zs _)
    (cut_endpoints hc (hw.runs true).1.1 (on (by linarith) (by linarith) true)
      (on (by linarith) (by linarith) true) (le (by linarith)))
  exact ⟨n₀,n₂,h3,h4,by linarith⟩

end TetrominoDeposition.Exchange.Match
