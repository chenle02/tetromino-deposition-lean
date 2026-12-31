/-
Le Chen. P:sh-chord, A1: the interval of displacements for a speed that need not be even.
Book, Chapter 20. Each end has its own rate (`end_bounds`). The other lemmas are those of
Cell/AllowedCompact, WidthBounds, WidthOrder and WidthConcave without the hypothesis that v is
even.
-/
module

public import TetrominoDeposition.Sh.SlopesTarget
public import TetrominoDeposition.Cell.WidthOrder
public import TetrominoDeposition.Cell.WidthConcave

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Sh.Link.Slope

open Cell Cell.Chord

variable {v : ℝ → ℝ} {A B a b u w x y z ω c h s t e d p k r q X Y : ℝ}

lemma mirror_convex (hv : ConvexOn ℝ univ v) : ConvexOn ℝ univ fun x => v (-x) := by
  refine ⟨convex_univ,fun x _ y _ p q hp hq hpq => ?_⟩
  have k := hv.2 (mem_univ (-x)) (mem_univ (-y)) hp hq hpq
  have e : p • -x + q • -y = -(p • x + q • y) := by simp only [smul_eq_mul]; ring
  rwa [e] at k

/-- **The two ends.** An allowed displacement passes each end by at most e/ρ, at its own rate. -/
lemma end_bounds (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 0 < s) (he : 0 < e)
    (hx : X ∈ allowed v a s w e) :
    -(mirrorRate v a*s + e/edgeDist a w) ≤ X ∧ X ≤ leftRate v a*s + e/edgeDist a w := by
  have ha : -a ≤ a := by linarith [abs_nonneg w]
  refine ⟨?_,upper_end hv hw hs he (hx a ⟨ha,le_rfl⟩)⟩
  have hn : |-w| < a := by rwa [abs_neg]
  have hu : (a - -w)* -X ≤ s*((fun x => v (-x)) a - (fun x => v (-x)) (-w))+e := by
    have h := hx (-a) ⟨le_rfl,ha⟩
    simp only [neg_neg]
    linarith
  have hh := upper_end (mirror_convex hv) hn hs he hu
  simp only [edgeDist,abs_neg] at hh
  exact neg_le.mp hh

lemma allowed_compact (hv : ConvexOn ℝ univ v) (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    IsCompact (allowed v a s w e) :=
  isCompact_Icc.of_isClosed_subset (allowed_closed _ _ _ _ _) fun _ hx => end_bounds hv hw hs he hx

lemma allowed_endpoints (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    let S := allowed v a s w e
    IsLeast S (sInf S) ∧ IsGreatest S (sSup S) := by
  intro S
  have hc := allowed_compact hv hw hs he
  have hn : S.Nonempty := ⟨_,support_inside hv hs he a w⟩
  exact ⟨hc.isLeast_sInf hn,hc.isGreatest_sSup hn⟩

lemma allowed_interval (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    let S := allowed v a s w e
    S = Icc (sInf S) (sSup S) := by
  intro S
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hw hs he
  ext X
  refine ⟨fun h => ⟨hl.2 h,hr.2 h⟩,?_⟩
  rintro ⟨h₁,h₂⟩ x hx
  rcases le_total 0 (x-w) with h|h
  · exact (mul_le_mul_of_nonneg_left h₂ h).trans (hr.1 x hx)
  exact (mul_le_mul_of_nonpos_left h₁ h).trans (hl.1 x hx)

lemma width_pair (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e)
    (hx : X ∈ allowed v a s w e) (hy : Y ∈ allowed v a s w e) :
    Y-X ≤ width v a s w e := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hw hs he
  exact sub_le_sub (hr.2 hy) (hl.2 hx)

lemma width_lower (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    e/a ≤ width v a s w e := by
  have ha := (abs_nonneg w).trans_lt hw
  have hp : 0 < e/(2*a) := by positivity
  refine le_trans ?_ (width_pair hv hw hs he
    (support_band hv ha hw hs (k:=-(e/(2*a))) (by rw [abs_neg,abs_of_pos hp]))
    (support_band hv ha hw hs (k:=e/(2*a)) (by rw [abs_of_pos hp])))
  exact le_of_eq (by ring)

lemma width_upper (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) :
    width v a s w e ≤ (leftRate v a + mirrorRate v a)*s + 2*e/edgeDist a w := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hw hs he
  have h₁ := (end_bounds hv hw hs he hl.1).1
  have h₂ := (end_bounds hv hw hs he hr.1).2
  unfold width
  rw [mul_div_assoc]
  linarith

lemma width_mono (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hst : s ≤ t) (hed : e ≤ d) :
    width v a s w e ≤ width v a t w d := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hw hs he
  have hh := width_pair hv hw (hs.trans_le hst) (he.trans_le hed)
    (longer_support hv hst hed hl.1) (longer_support hv hst hed hr.1)
  rw [add_sub_add_right_eq_sub] at hh
  exact hh

lemma width_scaled_le (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hk : 0 < k) :
    k*width v a s w e ≤ width v a (k*s) w (k*e) := by
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hw hs he
  rw [width,mul_sub]
  exact width_pair hv hw (mul_pos hk hs) (mul_pos hk he) (scaled_allowed hk hl.1)
    (scaled_allowed hk hr.1)

lemma width_scale (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) (he : 0 < e) (hk : 0 < k) :
    width v a (k*s) w (k*e) = k*width v a s w e := by
  refine le_antisymm ?_ (width_scaled_le hv hw hs he hk)
  have hh := width_scaled_le hv hw (mul_pos hk hs) (mul_pos hk he) (inv_pos.mpr hk)
  rw [inv_mul_cancel_left₀ hk.ne',inv_mul_cancel_left₀ hk.ne'] at hh
  simpa only [mul_inv_cancel_left₀ hk.ne'] using mul_le_mul_of_nonneg_left hh hk.le

lemma width_concave (hv : ConvexOn ℝ univ v)
    (hw : |w| < a) (hs : 0 < s) :
    ConcaveOn ℝ (Ioi 0) (width v a s w) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy p b hp hb hs'
  have he : 0 < p*x+b*y := (convex_Ioi (𝕜:=ℝ) (0:ℝ)) hx hy hp hb hs'
  obtain ⟨hl,hr⟩ := allowed_endpoints hv hw hs hx
  obtain ⟨hl',hr'⟩ := allowed_endpoints hv hw hs hy
  have hh := width_pair hv hw hs he (allowed_mix hp hb hs' hl.1 hl'.1)
    (allowed_mix hp hb hs' hr.1 hr'.1)
  simp only [smul_eq_mul]
  unfold width at *
  linarith

end TetrominoDeposition.Sh.Link.Slope
