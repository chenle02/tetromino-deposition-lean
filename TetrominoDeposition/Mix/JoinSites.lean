/-
Le Chen. L:power-prescribed, uniformly in the fraction, from the run at mean velocity below
one. Book, L:power-follow and the last step of L:power-prescribed. The recursion goes back
from the output, always with the same input site x, and stops at a duration about s^(4/5).
-/
module

public import TetrominoDeposition.Mix.JoinStep
public import TetrominoDeposition.Mix.SpeedGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

/-- The chance that x misses the site z of the i-th cut by more than the allowance. -/
def trackMiss (X : Diagram S) (a e : ℝ) (s : Time) (x : ℤ) (i : ℕ) (z : ℤ) : ℝ :=
  X.law.real (unjoined X 0 (trackTime s i) x z
    (remainingValue X.speed a e s x (trackTime s i) z - 2*e))

lemma track_step {H : TailParameters} {a q w e E D : ℝ} {s : Time} {x : ℤ} {i : ℕ}
    (hH : H.Valid) (hr : H.τ+H.ε ≤ 1) (hp : 1/8 ≤ piecePower H) (hq : 8 ≤ q)
    (hk : H.K ∈ Usable X H a q) (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E) (hs : 0 < (s:ℝ))
    (hl : 1000 ≤ (trackTime s i:ℝ)) (hD : 0 ≤ D)
    (hf : ∀ z, atBudget X.speed a w e E s x (trackTime s (i+1)) z →
      trackMiss X a e s x (i+1) z ≤ D) (y : ℤ)
    (hy : atBudget X.speed a w e E s x (trackTime s i) y) :
    trackMiss X a e s x i y ≤
      testBill (pieceBound H X.speed a w s e E) (piecePower H) q i+D := by
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have hev := fun y => (hsym y).1
  have ha := (abs_nonneg w).trans_lt hw
  let l := trackTime s i
  have hl0 : 0 < (l:ℝ) := by linarith
  have hls : l ≤ s := track_le s i
  let h := pieceTolerance s e l
  have hh : 0 < h := tolerance_pos he hl0 hs
  let B := pieceBound H X.speed a w s e E
  have hB : 0 ≤ B := by
    have h₁ := envelope_nonneg hH hw hs X.speed e
    simp only [B]
    unfold pieceBound
    positivity
  have hc := (trackingExpense H hH hr hp X.speed hv hev a w s e E hw hs he hE).1
    l ((x:ℝ)-y) hl0 hls hy
  have hrem : (trackTime s (i+1):ℝ) + share*(l:ℝ) = (l:ℝ) := by
    rw [track_succ,remaining_real]
    ring
  have hd1 : 1 ≤ share*(l:ℝ) := by
    simp only [share]
    linarith
  have hh' := mul_pos share_pos hh
  have key := join_step (X := X) (u := (trackTime s (i+1):ℝ)) (d := share*(l:ℝ))
    (h := share*h) (R := (B*((l:ℝ)/s)^(piecePower H))^q) (D := D)
    (m := centreTest X.speed a l ((x:ℝ)-y) h)
    (c := remainingValue X.speed a e s x l y - 2*e)
    (U := pieceTilts X.speed a l ((x:ℝ)-y) h w) (x := x) (y := y)
    (G := atBudget X.speed a w e E s x (trackTime s (i+1)))
    (V := fun z => remainingValue X.speed a e s x (trackTime s (i+1)) z - 2*e)
    (trackTime s (i+1)).2 (zero_le_one.trans hd1) (test_count _ _ _ _ _ _)
    (by simp [pieceTilts]) (by positivity) hD ?_ hf ?_
  · rw [hrem] at key
    refine key.trans (le_of_eq ?_)
    have eq : (l:ℝ)/s = (1-share)^i := by
      simp only [l]
      rw [track_real,mul_div_cancel_right₀ _ hs.ne']
    rw [eq]
    rfl
  · intro p hp'
    obtain ⟨hi,_,_,hb⟩ := hc p (test_location hv ha hl0 hh hp')
    have hi' := envelope_nonneg hH hi (mul_pos share_pos hl0) X.speed (share*h)
    exact (hk.2 _ hd1 p hi y _ hh').trans
      (Real.rpow_le_rpow (div_nonneg hi' hh'.le) hb (by linarith))
  · intro z p h₁ h₂
    have ht : fourTests X.speed a l ((x:ℝ)-y) h w p ((z:ℝ)-y) :=
      ⟨h₁,
        h₂ (centreTest X.speed a l ((x:ℝ)-y) h - testRadius X.speed a l ((x:ℝ)-y) h)
          (by simp [pieceTilts]),
        h₂ (centreTest X.speed a l ((x:ℝ)-y) h + testRadius X.speed a l ((x:ℝ)-y) h)
          (by simp [pieceTilts]),
        h₂ w (by simp [pieceTilts])⟩
    have had := advance hv hw he hE hl0 hls hy ht
    rw [← track_succ] at had
    exact ⟨had.1,by linarith only [had.2]⟩

/-- The recursion from the full duration to the j-th cut. -/
lemma track_all {H : TailParameters} {a q w e E D : ℝ} {s : Time} {x y : ℤ} {j : ℕ}
    (hH : H.Valid) (hr : H.τ+H.ε ≤ 1) (hp : 1/8 ≤ piecePower H) (hq : 8 ≤ q)
    (hk : H.K ∈ Usable X H a q) (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (hj : 1000 ≤ (trackTime s j:ℝ)) (hD : 0 ≤ D)
    (hl : tiltLoss X.speed a s ((x:ℝ)-y) w ≤ E)
    (hf : ∀ z, atBudget X.speed a w e E s x (trackTime s j) z → trackMiss X a e s x j z ≤ D) :
    X.law.real (unjoined X 0 s x y (bestValue X.speed a s ((x:ℝ)-y) - 54*e)) ≤
      4000*(pieceBound H X.speed a w s e E)^q + D := by
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have hs : 0 < (s:ℝ) := lt_of_lt_of_le (by linarith : 0 < (trackTime s j:ℝ)) (track_le s j)
  let B := pieceBound H X.speed a w s e E
  have hB : 0 ≤ B := by
    have h₁ := envelope_nonneg hH hw hs X.speed e
    simp only [B]
    unfold pieceBound
    positivity
  have h := pay_backwards (F := fun i z => trackMiss X a e s x i z - D)
    (A := fun i => atBudget X.speed a w e E s x (trackTime s i)) (j := j) _
    (bill_nonneg hB (piecePower H) q) (fun z hz => sub_nonpos.mpr (hf z hz))
    (fun i hi R hR hn z hz => by
      have hb := track_step hH hr hp hq hk hw he hE hs (track_large s hi.le hj) (add_nonneg hR hD)
        (fun z hz => sub_le_iff_le_add.mp (hn z hz)) z hz
      linarith only [hb]) y
    (by simpa only [track_initial] using begin_budget hs hl e)
  have hsum := (trackingExpense H hH hr hp X.speed hv (fun y => (hsym y).1)
    a w s e E hw hs he hE).2 q hq j
  have eq : bestValue X.speed a s ((x:ℝ)-y) - 54*e =
      remainingValue X.speed a e s x (trackTime s 0) y - 2*e := by
    unfold remainingValue pieceTolerance
    rw [track_initial,div_self hs.ne',Real.one_rpow]
    ring
  have h0 := sub_le_iff_le_add.mp (h.trans hsum)
  simp only [trackMiss] at h0
  rw [← eq,track_initial] at h0
  exact h0

theorem join_of_run (hR : UniformRun.{v}) : UniformJoin.{v} := by
  intro b hb
  have hb0 := zero_lt_one.trans_le hb
  let g := b⁻¹/2
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb0
  have hbi' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hg : 0 < g := half_pos hbi
  let r := 1-g
  have hr₀ : 0 < r := by simp only [r,g]; linarith
  have hr₁ : r < 1 := sub_lt_self _ hg
  let G := 1+8*(Real.exp 1+1)
  have hG : 0 < G := by have := Real.exp_pos 1; simp only [G]; linarith
  let V := max (b+1) (G/((1-r)/2)+1)
  have hV : b+1 ≤ V := le_max_left _ _
  have hVG : G ≤ (1-r)/2*(V-1) := by
    rw [mul_comm,← div_le_iff₀ (half_pos (sub_pos.mpr hr₁))]
    exact le_sub_iff_add_le.mpr (le_max_right _ _)
  obtain ⟨_,_,hF⟩ := uniformScore.{v} 0 le_rfl
  refine ⟨513000,by norm_num,fun q hq => ?_⟩
  obtain ⟨T₁,hT₁,hR⟩ := hR r V q hr₀ hr₁ (by linarith) hq
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    ((tp_shrink (by norm_num : (510:ℝ) < 609) 114 hg).and
      ((tp_absorb (by norm_num : (-45:ℝ) < -3) 57).and
        ((tp_absorb (by norm_num : (420:ℝ) < 712) 2).and
          ((tp_grows (by norm_num : (0:ℝ) < 712) 2000).and
            (tp_absorb (by norm_num : (800:ℝ) < 801) 3)))))
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),?_⟩
  intro S _ X a ha T hT H hH hr hp hk t s w e E ht hw hρ hs hu he he' hE hE' hE'' x y hx F
  have hT' := (le_max_left _ _).trans hT
  have hT1 := hT₁.trans hT'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hT₂ T ((le_max_right _ _).trans hT)
  obtain ⟨hv,hLip,hsym,hv0⟩ := (hF S X).2.2
  have hsh := unjoined_shift X t s x y (bestValue X.speed a s ((x:ℝ)-y) - 513000*e)
  refine ⟨hsh.1,hsh.2.trans_le ?_⟩
  have tpe (c : ℝ) : T^(c/1000) = tp T c := rfl
  have hs' : tp T 890 ≤ s := by
    rw [← tpe]; norm_num; norm_num at hs; exact hs
  have he₀ : tp T 440 ≤ e := by
    rw [← tpe]; norm_num; norm_num at he; exact he
  have he₁ : T^(51/100 : ℝ) = tp T 510 := by rw [← tpe]; norm_num
  have hE₁ : T^(5/1000 : ℝ) = tp T 5 := tpe 5
  have hρ' : tp T (-3) ≤ edgeDist a w := hρ
  rw [he₁] at he' hE'
  rw [hE₁] at hE''
  have he0 := (tp_pos hT1 _).trans_le he₀
  have hs0 := (tp_pos hT1 _).trans_le hs'
  let s' : Time := ⟨s,hs0.le⟩
  obtain ⟨j,hl,hl'⟩ := track_cut (s := s') hT1 hs' hu h₅
  have ha1 : leftRate X.speed (a+1) ≤ 1 := by
    have h := left_support hv (a+1) (a+1+1)
    have h' := (abs_le.mp (hLip (a+1+1) (a+1))).2
    rw [show a+1+1-(a+1) = 1 by ring,abs_one] at h'
    linarith
  have hgb : g ≤ b⁻¹ := by simp only [g]; linarith
  have hrate : leftRate X.speed a + g ≤ r := by
    have := ha.2.2.2 1 ⟨one_pos,le_rfl⟩
    simp only [r,g]
    linarith
  have hlast : ∀ z, atBudget X.speed a w e E s' x (trackTime s' j) z →
      trackMiss X a e s' x j z ≤ T^(-10*q) := by
    intro z hz
    obtain ⟨h₆,h₇⟩ := value_at_cut (s := s') hT1 hl hs0 hg hrate
      ((add_le_add_left ha.2.1 1).trans hV)
      h₁ h₂ hw hρ' he₀ he' hE hE' hE'' hv (fun y => (hsym y).1)
      (fun d hd => (add_le_add_right
        (mul_le_mul_of_nonneg_right hgb (sq_nonneg d)) _).trans (ha.2.2.2 d hd)) hz
    have hrun := (hR S X (hv0.trans hVG) T hT' (trackTime s' j)
      (by
        have : tp T 420 ≤ (trackTime s' j:ℝ) := by linarith only [hl,h₃]
        rw [← tpe] at this; norm_num at this; norm_num; exact this)
      (by rw [← tpe] at hl'; exact hl') x z h₆).2
    refine (measureReal_mono (unjoined_mono X 0 _ x z ?_)).trans hrun
    refine h₇.trans (le_of_eq ?_)
    rw [← tpe]
    norm_num
  have hall := track_all (s := s') hH hr hp hq hk hw he0 hE (by linarith only [hl,h₄])
    (by positivity) hx hlast
  change X.law.real (unjoined X 0 s x y (bestValue X.speed a s ((x:ℝ)-y) - 54*e)) ≤ _ at hall
  refine (measureReal_mono (unjoined_mono X 0 s x y (by linarith))).trans (hall.trans ?_)
  have hB : 0 ≤ pieceBound H X.speed a w s e E := by
    have h₁ := envelope_nonneg hH hw hs0 X.speed e
    unfold pieceBound
    positivity
  have hBq := Real.rpow_nonneg hB q
  change 4000*(pieceBound H X.speed a w s e E)^q + T^(-10*q) ≤
    513000*(pieceBound H X.speed a w s e E)^q + T^(-10*q)
  linarith only [hBq]

end TetrominoDeposition.Mix
