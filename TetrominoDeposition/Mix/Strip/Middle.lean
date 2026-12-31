/-
Le Chen. L:mix-a71: the tracking of the least costs and the groups
between added launches. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.StripLinesTarget
public import TetrominoDeposition.Mix.Strip.Old
public import TetrominoDeposition.Shells.Lines.OneSystem

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ Tag)
open Shells Shells.Lines
open Diameter (splice_before_lt_after)

variable {κ : Const}

/-- The second conclusion for a path with the used launches q 0, …, q n in the panels
m 0, …, m n. The bounds are A for a group, O for an outside part from below, M for a part
that leaves a tube; ρ and τ bound the range and the duration of an outside part. -/
theorem listed_single (U : Units κ) {a s r d t g δ D e s₀ H σ : ℝ} {K k₀ : ℕ}
    {l : Fin k₀ → Datum} {Y : AxisZ} {p : History} {N : Set (ℝ × Tag)} {n : ℕ} {q : ℕ → ℝ × Tag}
    {m : ℕ → ℕ} (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none)
    (hr : 0 < r) (hW : 0 < U.S.W r) (hB : 0 < U.b r) (hd : 0 < d) (ht : 0 < t) (hK : 0 < K)
    (hs : s = r*t) (hKd : (K:ℝ)*t = d) (hD : 0 ≤ D) (hl : Allowed D δ d l)
    (hσ : σ*K = s₀*U.b r) (h₀ : before a ≤ p.first) (h₁ : p.last ≤ after (a+d*r))
    (hm : ∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) {A O M ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hM : D*U.b r+A ≤ M)
    (group : ∀ i j, i ≤ j → j ≤ n → ∀ z,
      Inside a s (tube (U.S.W r) g d t (l z)) K p (before (q i).1) (after (q j).1) →
        (-σ+(l z).2.2*U.b r/K)*((m j:ℝ)-m i+1)-A ≤
          (p.restrict (before (q i).1) (after (q j).1)).cost U.v)
    (single : ∀ i ≤ n, OneLine a s (fun z => tube (U.S.W r) g d t (l z)) K p q i i)
    (dear : ∀ k < n, ∀ z, p.site (before (q (k+1)).1) ∈ tube (U.S.W r) g d t (l z) (m (k+1)) →
      (∃ b, IsLayer none b ∧ before (q k).1 ≤ b ∧ b ≤ before (q (k+1)).1 ∧
        ∃ m' < K, before (a+m'*s) ≤ b ∧ b ≤ before (a+m'*s+s) ∧
          p.site b ∉ tube (U.S.W r) g d t (l z) m') → M ≤ rest p U.v σ q m k)
    (low₀ : -O ≤ (p.restrict p.first (before (q 0).1)).cost U.v+σ*m 0)
    (low₁ : -O ≤ (p.restrict (after (q n).1) p.last).cost U.v+σ*((K:ℝ)-m n-1))
    (outer₀ : (p.restrict p.first (before (q 0).1)).cost U.v+σ*m 0 ≤ H*U.b r+O+(D*U.b r+A) →
      ((m 0:ℝ)+1)*s ≤ τ*r ∧ ∀ b, p.On none b → b ≤ before (q 0).1 →
        |(p.site b:ℝ)-p.site (before (q 0).1)| ≤ ρ*U.S.W r)
    (outer₁ : (p.restrict (after (q n).1) p.last).cost U.v+σ*((K:ℝ)-m n-1) ≤
        H*U.b r+O+(D*U.b r+A) →
      ((K:ℝ)-m n)*s ≤ τ*r ∧ ∀ b, p.On none b → after (q n).1 ≤ b →
        |(p.site b:ℝ)-p.site (after (q n).1)| ≤ ρ*U.S.W r)
    (hdear : H*U.b r+2*O+2*(D*U.b r+A) < M) (hτe : τ ≤ e) (he : ρ+(g+D*t)+D*τ ≤ e)
    (hcost : D*U.b r*(2*τ/d)+A+2*O ≤ e*U.b r) (hc : p.cost U.v ≤ (-s₀+H)*U.b r) :
    time p.first ≤ a+e*r ∧ a+(d-e)*r ≤ time p.last ∧
      ∃ i, NearLine (U.S.W r) a r d e (l i) p ∧ (-s₀+(l i).2.2-e)*U.b r ≤ p.cost U.v := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hend : (K:ℝ)*s = d*r := by rw [hs,← hKd]; ring
  have hle {i : ℕ} (hi : i ≤ n) : (m i:ℝ)+1 ≤ K := by exact_mod_cast (hm i hi).1
  have hoff (z : Fin k₀) : |(l z).2.2*U.b r| ≤ D*U.b r := by
    rw [abs_mul,abs_of_pos hB]
    exact mul_le_mul_of_nonneg_right (hl.1 z).2.2.2 hB.le
  obtain ⟨⟨z,hz⟩,-,c₀,c₁⟩ := cheap_one_line (σ := σ) (v := U.v) (O := O) (W := H*U.b r) h cut hp m
      hM
    (fun i j hij hj ⟨z,hz⟩ => by
      have h₂ : (m i:ℝ) ≤ m j := by exact_mod_cast h.panel_le hs' hm hij hj
      have h₃ := hle hj
      have h₄ : (0:ℝ) ≤ m i := Nat.cast_nonneg _
      exact part_low (hoff z) (by linarith) (by linarith) (group i j hij hj z hz))
    single dear (fun i hi => ⟨(hm i hi).1,(hm i hi).2.1,(hm i hi).2.2.le⟩) low₀ low₁
    (by linarith) hdear
  obtain ⟨u₀,r₀⟩ := outer₀ c₀
  obtain ⟨u₁,r₁⟩ := outer₁ c₁
  obtain ⟨-,p₀,p₀'⟩ := hm 0 n.zero_le
  obtain ⟨-,p₁,p₁'⟩ := hm n le_rfl
  have hτr := mul_le_mul_of_nonneg_right hτe hr.le
  have t₀ := Interior.time_mono h₀
  have t₁ := Interior.time_mono h₁
  change a ≤ time p.first at t₀
  change time p.last ≤ a+d*r at t₁
  have hm₀ : (0:ℝ) ≤ m 0*s := by positivity
  have hmn := mul_le_mul_of_nonneg_right (hle le_rfl) hs'.le
  obtain ⟨f₀,f₁⟩ := near_faces h m p₀'.le p₁ u₀ u₁
  refine ⟨by linarith,by linarith,z,?_,?_⟩
  · exact h.near (S := U.S) hr hW hd hs ht (hl.1 z).2.2.1 hD hρ hτ hz (by linarith) (by linarith)
      (by linarith) (by linarith) r₀ r₁ he
  · have hθ : (m 0:ℝ)+((K:ℝ)-m n-1) ≤ 2*τ/d*K := by
      have h₂ : ((m 0:ℝ)+((K:ℝ)-m n-1))*s ≤ 2*τ/d*K*s := by
        have : 2*τ/d*K*s = 2*(τ*r) := by
          rw [mul_assoc,hend]; field_simp
        rw [this]
        linarith
      exact le_of_mul_le_mul_right h₂ hs'
    have h₃ := full_cost h cut hp m hK (hoff z) (hle le_rfl) (group 0 n n.zero_le le_rfl z hz)
      low₀ low₁ hθ
    rw [hσ] at h₃
    linarith

/-- The best path in the tube gives the first conclusion. -/
theorem best_follows (U : Units κ) {a s r d t g D E σ s₀ e : ℝ} {K : ℕ} {l : Datum} {X : AxisZ}
    {y : ℕ → ℤ} {k : ℤ} (cut : Cutting X) (hr : 0 < r) (hW : 0 < U.S.W r) (hd : 0 < d) (ht : 0 < t)
    (hK : 0 < K) (hs : s = r*t) (hKd : (K:ℝ)*t = d) (hz : |l.2.1-l.1| ≤ D*d) (hD : 0 ≤ D)
    (he : g+D*t ≤ e) (hy₀ : y 0 = round (U.S.W r*l.1)) (hy : y K = round (U.S.W r*l.2.1))
    (h : Best a s U.v (tube (U.S.W r) g d t l) (y 0) K (y K) k X)
    (near : |U.v*(K*s)-k-target σ (l.2.2*U.b r) K K| ≤ E)
    (hσ : σ*K = s₀*U.b r) (hE : E ≤ e*U.b r) : FollowsLine (U.S.W r) (U.b r) U.v a r d e s₀ l X :=
        by
  have hs' : 0 < s := by rw [hs]; positivity
  have hend : a+K*s = a+d*r := by rw [hs,← hKd]; ring
  obtain ⟨p,hp,hi,hf,hc⟩ := h.path cut hs'.le
  refine ⟨p,hend ▸ hp.1,hi.trans hy₀,hf.trans hy,
    tubed_near (S := U.S) hr hW hd ht hK hs hKd hz hD he hp,?_⟩
  have h₁ := (abs_le.mp near).2
  have h₂ : target σ (l.2.2*U.b r) K K = -(s₀*U.b r)+l.2.2*U.b r := by
    have : (K:ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [target,hσ,div_self this,mul_one]
  rw [h₂] at h₁
  rw [hc]
  linarith

/-- The constants: R for the saving of a panel, θ for the number of panels of a short part,
β for its scale, δ for the distance of the site off the tube from the end. -/
theorem between_dear :
    Ev κ fun U s => ∀ (ε C D D₀ u a y y' r d t g ρ R δ β θ lam M : ℝ) (k K n i : ℕ)
        (X Y : AxisZ) (N : Set (ℝ × Tag)) (p : History) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ)
        (l : Datum),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X → Cutting Y →
      More X Y N → Listed N p n q → p.Valid Y none →
      0 < r → 0 < d → 0 < t → s = r*t → K*t = d → |l.2.1-l.1| ≤ D₀*d → 0 ≤ D₀ →
      (∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) → i < n →
      U.Comparison ε C k (a+m i*s) ((((m (i+1)-m i:ℕ):ℝ)+1)*s) y u X →
      U.Comparison ε C k (a+m i*s) ((((m (i+1)-m i:ℕ):ℝ)+1)*s) y' u X →
      |(p.site (after (q i).1):ℝ)-y| ≤ D*U.S.W s →
      |(p.site (before (q (i+1)).1):ℝ)-y'| ≤ D*U.S.W s →
      |(p.site (before (q (i+1)).1):ℝ)-U.S.W r*l.at d (m (i+1)*t)| ≤ ρ*U.S.W r →
      exitError κ D C u k+3 ≤ R → 0 < β → 0 ≤ δ → 7*R*U.b s ≤ lam*U.b r →
      δ*U.S.W r+1 ≤ (g-2*D₀*t-ρ-D₀*(θ*d+t))*U.S.W r →
      (∀ j : ℕ, (j:ℝ) < θ*K → U.b (((j:ℝ)+1)*s) ≤ β*U.b r) →
      (M+lam)*U.b r ≤ 3*R*(θ*K)*U.b s → M+lam ≤ δ/(2*κ.C*β) →
      (∃ b, IsLayer none b ∧ before (q i).1 ≤ b ∧ b ≤ before (q (i+1)).1 ∧
        ∃ m' < K, before (a+m'*s) ≤ b ∧ b ≤ before (a+m'*s+s) ∧
          p.site b ∉ tube (U.S.W r) g d t l m') →
        M*U.b r ≤ rest p U.v (4*R*U.b s) q m i := by
  filter_upwards [old_dear_paid,big_ge κ.t₀] with ⟨U,s⟩ hO hs₀
  dsimp only at hO hs₀ ⊢
  intro ε C D D₀ u a y y' r d t g ρ R δ β θ lam M k K n i X Y N p q m l hε hC hk hD hu cX cY hM hl
      hp
    hr hd ht hst hKt hz hD₀ hm hi hc hc' hy hy' hbox hR hβ hδ hκ hfar hsc long short
    ⟨b,hb,h₀,h₁,m',_,h₂,h₃,ho⟩
  have hs := U.pos_of_ge hs₀
  have hW := U.W_pos r
  have hlt := hl.lt i (i+1) i.lt_succ_self hi
  have H₀ := hl.hit i hi.le
  have H₁ := hl.hit (i+1) hi
  obtain ⟨-,p₀,p₀'⟩ := hm i hi.le
  obtain ⟨-,p₁,p₁'⟩ := hm (i+1) hi
  have hmm := hl.panel_le hs hm i.le_succ hi
  have hj : ((m (i+1)-m i:ℕ):ℝ) = m (i+1)-m i := Nat.cast_sub hmm
  have la : IsLayer none (after (q i).1) := .inr (.inl rfl)
  have lb : IsLayer none (before (q (i+1)).1) := .inl rfl
  have hle : before (q (i+1)).1 ≤ p.last := (splice_before_lt_after _).le.trans H₁.2.2.1
  have w : p.Within (after (q i).1) (before (q (i+1)).1) :=
    ⟨H₀.2.1.trans (splice_before_lt_after _).le,after_le_before hlt,hle⟩
  obtain ⟨ov,of,ol⟩ := hM.old cY hp la lb w (hl.between hi)
  obtain ⟨-,es,ef⟩ := Diameter.splice_restrict cY hp la lb w
  have hrest : rest p U.v (4*R*U.b s) q m i =
      (p.restrict (after (q i).1) (before (q (i+1)).1)).cost U.v+
        4*R*U.b s*(((m (i+1)-m i:ℕ):ℝ)-1) := by rw [hj]; rfl
  rw [hrest]
  refine hO ε C D u (a+m i*s) y y' r R δ β θ lam M k K (m (i+1)-m i) X _ hε hC hk hD hu cX hc hc' ov
    (by rw [of]; exact p₀) (by rw [ol,hj]; change (q (i+1)).1 ≤ _; linarith)
    (by rw [es]; exact hy) (by rw [ef]; exact hy') (U.b_pos r) hR hβ hδ hκ
    (fun hsmall => ⟨hsc _ hsmall,?_⟩) long short
  have hψ : (q (i+1)).1-(q i).1 ≤ (θ*d+t)*r := by
    have h₄ : ((m (i+1)-m i:ℕ):ℝ)*s ≤ θ*K*s := mul_le_mul_of_nonneg_right hsmall.le hs.le
    have h₅ : θ*K*s = θ*d*r := by rw [hst,← hKt]; ring
    rw [hj] at h₄
    linarith
  have hend : |(p.site (before (q (i+1)).1):ℝ)/U.S.W r-l.at d (((q (i+1)).1-a)/r)| ≤
      0+ρ+D₀*t := by
    rw [hst] at p₁ p₁'
    refine launch_near (m := m (i+1)) hW hd hz hD₀ hbox
      (by rw [le_div_iff₀ hr]; linarith) (by rw [div_le_iff₀ hr]; linarith) ?_
    change |(p.site _:ℝ)-p.site _| ≤ 0*U.S.W r
    simp
  obtain ⟨c,hc₁,hc₂⟩ := leaves_far cY hp hr hW hd hst hz hD₀ H₀.2.1 hle hlt hψ hend hb h₀ h₁ h₂
    h₃ ho
  exact ⟨c,hc₁,le_trans (by linarith) hc₂⟩

/-- From an added launch w to a site j at the end of the panel that starts at the time t.
The launch comes at least s/8+1 before this end. -/
theorem finish_new {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost κ D C u k ∧ ρ = stepRange κ D C u k ∧ 0 < L ∧ 0 < ρ ∧
      Ev κ fun U s => ∀ (t y : ℝ) (X Y : AxisZ)
      (N : Set (ℝ × Tag)), RegularAxis X → More X Y N →
      (∀ q ∈ N, ∀ z, ¬ Launch X q.1 z) → U.Comparison ε C k t s y u X →
      ∀ w : ℝ × Tag, t ≤ w.1 → w.1+1+s/8 ≤ t+s → ∀ (J : Set ℤ) (i j : ℤ),
        |(i:ℝ)-y| ≤ D*U.S.W s → |(j:ℝ)-y| ≤ D*U.S.W s → siteWindow i (ρ*U.S.W s) ⊆ J →
          ∃ r : History, r.Across Y none (after w.1) (before (t+s)) ∧ r.Confined none J ∧
            r.start = i ∧ r.finish = j ∧ r.cost U.v ≤ L*U.b s := by
  obtain ⟨A,ρ,eA,eρ,hA,hρ,hl⟩ := old_link (κ := κ) hD hu hC hk hε
  have hV := κ.V_ge
  refine ⟨κ.V+2*A+1,ρ,by rw [eA]; rfl,eρ,by positivity,hρ,?_⟩
  filter_upwards [hl,ev_one,big_ge κ.t₀] with ⟨U,s⟩ h hB hs₀
  dsimp only at h hB hs₀ ⊢
  intro t y X Y N hX hM hq hc w h₁ h₂ J i j hi hj hJ
  have hs := U.pos_of_ge hs₀
  have hW := U.W_pos s
  have hold := h t y X (cut X hX) hc (w.1+1) (t+s-(w.1+1)) (by linarith) (by linarith)
    (by linarith) i j hi hj
  have hnew := hM.links cut hX hq hold
  have hi' : i ∈ siteWindow (i:ℝ) (ρ*U.S.W s) := by
    change |(i:ℝ)-i| ≤ _
    rw [sub_self,abs_zero]
    positivity
  obtain ⟨r,hr,hr₁,hr₂,hr₃,hr₄⟩ := stay_link hM.regular (cut Y hM.regular) zero_lt_one hi' hnew
  rw [show w.1+1+(t+s-(w.1+1)) = t+s by ring] at hr
  refine ⟨r,hr,fun c hc' => hJ (hr₁ c hc'),hr₂,hr₃,hr₄.trans ?_⟩
  have : U.v*1 ≤ κ.V*U.b s := by
    rw [mul_one]
    exact ((le_abs_self _).trans U.v_abs).trans (le_mul_of_one_le_right hV hB)
  have : 0 ≤ A*U.b s := mul_nonneg hA.le (zero_le_one.trans hB)
  linarith

/-- The upper half between least costs. A return of the changed clocks saves H `U.b s` at the
site i, in the middle part of the panel. -/
theorem up_new {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost κ D C u k ∧ ρ = stepRange κ D C u k ∧ 0 < L ∧ 0 < ρ ∧
      Ev κ fun U s => ∀ (a c H w : ℝ) (X Y : AxisZ)
      (N : Set (ℝ × Tag)) (J : ℕ → Set ℤ) (x₀ : ℤ) (n : ℕ) (y y' i r r' : ℤ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ z, ¬ Launch X q.1 z) →
      U.Comparison ε C k (a+n*s) s c u X →
      |(y:ℝ)-c| ≤ D*U.S.W s → |(y':ℝ)-c| ≤ D*U.S.W s → |(i:ℝ)-c| ≤ D*U.S.W s →
      siteWindow y (ρ*U.S.W s) ⊆ J n → siteWindow i (ρ*U.S.W s) ⊆ J n → siteWindow i w ⊆ J n →
      Return U.v (a+n*s+3*s/8) (s/4) w (H*U.b s) i Y →
      Best a s U.v J x₀ n y r Y → Best a s U.v J x₀ (n+1) y' r' Y →
        U.v*((n+1:ℕ)*s)-r' ≤ U.v*(n*s)-r-(H-L)*U.b s := by
  obtain ⟨A,ρ,eA,eρ,hA,hρ,hl⟩ := old_link (κ := κ) hD hu hC hk hε
  have hV := κ.V_ge
  refine ⟨κ.V+2*A+1,ρ,by rw [eA]; rfl,eρ,by positivity,hρ,?_⟩
  filter_upwards [hl,ev_one,big_ge κ.t₀] with ⟨U,s⟩ h hB hs₀
  dsimp only at h hB hs₀ ⊢
  intro a c H w X Y N J x₀ n y y' i r r' hX hM hq hc hy hy' hi hJ hJ' hw hg hb hb'
  have hs := U.pos_of_ge hs₀
  have mono {t h r : ℝ} {I I' W W' : Set ℤ} (hWW : W ⊆ W')
      (hh : GainLinks.Links t h U.v r I I' W Y) : GainLinks.Links t h U.v r I I' W' Y := by
    intro x hx z hz
    obtain ⟨p,⟨hp,hj⟩,hp'⟩ := hh x hx z hz
    exact ⟨p,⟨hp,fun d hd => hWW (hj d hd)⟩,hp'⟩
  have h₁ := mono hJ (hM.links cut hX hq (h (a+n*s) c X (cut X hX) hc (a+n*s) (3*s/8) le_rfl
    (by linarith) (by linarith) y i hy hi))
  have h₂ := mono hJ' (hM.links cut hX hq (h (a+n*s) c X (cut X hX) hc (a+n*s+3*s/8+s/4) (3*s/8)
    (by linarith) (by linarith) (by linarith) i y' hi hy'))
  have h₃ := Best.up (cut Y hM.regular) hb hb' (by ring) h₁ hg hw h₂
  have : 0 ≤ κ.V*U.b s := mul_nonneg hV (zero_le_one.trans hB)
  linarith

/-- Z has the launches of Y that the tube sees in this panel, and it satisfies the cost
estimates there. -/
theorem new_floor :
    Ev κ fun U s => ∀ (ε C D u t y : ℝ) (k : ℕ) (Y Z : AxisZ) (J : Set ℤ) (b d : ℝ)
      (o : History), ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      U.Comparison ε C k t s y u Z →
      (∀ r ∈ Icc t (t+s), ∀ z : Tag, z.1 ∈ J → (Launch Y r z ↔ Launch Z r z)) →
      t ≤ b → d ≤ t+s → o.Across Y none (before b) (after d) → o.Confined none J →
      |(o.start:ℝ)-y| ≤ D*U.S.W s →
        -((exitError κ D C u k+3)*U.b s) ≤ o.cost U.v := by
  filter_upwards [part_floor] with ⟨U,s⟩ h
  dsimp only at h ⊢
  intro ε C D u t y k Y Z J b d o hε hC hk hD hu hc he hb hd ho hj hy
  have hz := Interior.cyl_persist ho hj fun r hr z hz => he r ⟨hb.trans hr.1,hr.2.trans hd⟩ z hz
  exact h ε C D u t y k Z o hε hC hk hD hu hc hz.1 (by rw [hz.2.1]; exact hb)
    (by rw [hz.2.2]; exact hd) (min_le_iff.mpr (.inl hy))

/-- E:tt-track. D is the size of the boxes and D' that of the tube, in units of W_s. -/
theorem tuned {D C u ε : ℝ} {ν : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ ν) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost κ D C u ν ∧ ρ = stepRange κ D C u ν ∧ 0 < L ∧ 0 < ρ ∧
      Ev κ fun U s =>
      ∀ (a D' A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ) (K : ℕ) (X Y : AxisZ) (N : Set (ℝ × Tag))
        (Z : ℕ → AxisZ) (J : ℕ → Set ℤ) (z : ℕ → ℝ) (y k i : ℕ → ℤ) (e : ℕ → Bool)
        (T : ℕ → ℝ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      -- the old cost estimates, for one panel and for all slabs of panels in the strip
      (∀ n < K, U.Comparison ε C ν (a+n*s) s (z n) u X) →
      (∀ m j i : ℕ, m+j < K → i < K →
        U.Comparison ε C ν (a+m*s) (((j:ℝ)+1)*s) (z i) u X) →
      -- the tube, the rounded sites and the boxes
      0 < D' → (∀ n < K, J n ⊆ siteWindow (z n) (D'*U.S.W s)) →
      (∀ n < K, ∀ j : ℤ, |(j:ℝ)-z n| ≤ D*U.S.W s → siteWindow j (ρ*U.S.W s) ⊆ J n) →
      (∀ n < K, |(y n:ℝ)-z n| ≤ D*U.S.W s ∧ |(y (n+1):ℝ)-z n| ≤ D*U.S.W s ∧
        |(i n:ℝ)-z n| ≤ D*U.S.W s ∧ siteWindow (i n) w ⊆ J n) →
      (∀ n < K, ∀ q ∈ N, a+n*s ≤ q.1 → q.1 < a+n*s+s → ∀ j ∈ J n, |(j:ℝ)-q.2.1| ≤ 1 →
        |(j:ℝ)-z n| ≤ D*U.S.W s ∧ q.1+1+s/8 ≤ a+n*s+s) →
      -- the return and the cost estimates after the change of one panel
      (∀ n < K, Return U.v (a+n*s+3*s/8) (s/4) w ((if e n then H₁ else H₂)*U.b s) (i n) Y) →
      1 ≤ u₁ → 1 ≤ u₂ →
      (∀ n < K, U.Comparison ε C ν (a+n*s) s (z n) (if e n then u₁ else u₂) (Z n) ∧
        ∀ r ∈ Icc (a+n*s) (a+n*s+s), ∀ t : Tag, t.1 ∈ J n →
          (Launch Y r t ↔ Launch (Z n) r t)) →
      -- the constants
      exitError κ D' C u ν+3 ≤ A → exitError κ D C u₁ ν+3 ≤ R₁ →
      exitError κ D C u₂ ν+3 ≤ R₂ → 20*R₁ ≤ R₂ → 2*A+L ≤ H₁ → H₁ ≤ H₂ → 10*R₁+L ≤ H₂ →
      L+4*A ≤ R₁ → 0 ≤ A →
      -- the targets and the test
      T 0 = 0 → (∀ j < K, 3*R₁*U.b s ≤ T j-T (j+1) ∧ T j-T (j+1) ≤ 5*R₁*U.b s) →
      (∀ j ≤ K, Best a s U.v J (y 0) j (y j) (k j) Y) →
      (∀ j < K, (e j = true ↔ Reach a s U.v J (y 0) j (y j) ⌈U.v*(j*s)-T j⌉ Y)) →
        ∀ j ≤ K, |U.v*(j*s)-k j-T j| ≤ 3*R₂*U.b s := by
  obtain ⟨L₁,ρ₁,eL₁,eρ₁,hL₁,hρ₁,hf⟩ := finish_new (κ := κ) hD hu hC hκ hε cut
  obtain ⟨L₂,ρ₂,eL₂,eρ₂,hL₂,hρ₂,hg⟩ := up_new (κ := κ) hD hu hC hκ hε cut
  refine ⟨max L₁ L₂,max ρ₁ ρ₂,by rw [eL₁,eL₂,max_self],by rw [eρ₁,eρ₂,max_self],by positivity,by
      positivity,?_⟩
  filter_upwards [hf,hg,old_parts,new_floor,big_ge κ.t₀] with ⟨U,s⟩ hf hg ho hn hs₀
  dsimp only at hf hg ho hn hs₀ ⊢
  intro a D' A u₁ u₂ H₁ H₂ R₁ R₂ w K X Y N Z J z y k i e T hX hM hq hc hc' hD' hJ hJ' hy hN
    hr hu₁ hu₂ hZ hA hR₁ hR₂ hR hH₁ hH hH₂ hL hA₀ hT₀ hT best lev
  have hs := U.pos_of_ge hs₀
  have hb := U.b_pos s
  have hW := U.W_pos s
  have hY := cut Y hM.regular
  set L := max L₁ L₂ with hLdef
  have hL₀ : 0 < L := by positivity
  have wide {ρ' : ℝ} (h : ρ' ≤ max ρ₁ ρ₂) (j : ℤ) :
      siteWindow (j:ℝ) (ρ'*U.S.W s) ⊆ siteWindow j (max ρ₁ ρ₂*U.S.W s) :=
    fun x hx => le_trans hx (mul_le_mul_of_nonneg_right h hW.le)
  have hR₀ : 0 ≤ R₁ := by linarith
  have hCL : 2*A/L*L = 2*A := div_mul_cancel₀ _ hL₀.ne'
  refine greedy (G₁ := H₁-L) (G₂ := H₂-L) (L := L) (C := 2*A/L) hb.le (by positivity) hL₀.le
    hR₀ hR (by rw [hCL]; linarith) (by linarith) (by linarith)
    (by rw [add_mul,mul_assoc,hCL]; linarith) rfl hT₀ hT best lev (fun n hn' => ?_)
    (fun n hn' => ?_)
  · -- the upper half
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hy n hn'
    have h := hg a (z n) _ w X Y N J (y 0) n (y n) (y (n+1)) (i n) (k n) (k (n+1)) hX hM hq
      (hc n hn') h₁ h₂ h₃ ((wide (le_max_right _ _) _).trans (hJ' n hn' _ h₁))
      ((wide (le_max_right _ _) _).trans (hJ' n hn' _ h₃)) h₄ (hr n hn')
      (best n hn'.le) (best (n+1) hn')
    refine h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ hb.le) _)
    have := le_max_right L₁ L₂
    split_ifs <;> linarith
  · -- the lower half
    have hold := ho ε C D' u a A ν n X z J hε hC hκ hD' hu
      (fun j hj => hJ j (hj.trans_lt hn')) hA (fun m j i h₁ h₂ => hc' m j i (by omega) (by omega))
    refine Best.down hY hM hs hb.le (by positivity) hL₀.le ?_ rfl
      (fun m hm => best m (hm.trans hn')) (fun m hm q hq' h₁ h₂ j hj hd => ?_)
      (fun m hm c d hc₁ hd₁ h₁ h₂ h₃ o ho' hs' => ?_)
      (fun q hq' q' _ h₁ h₂ h₃ o ho' hj hst _ => ?_)
    · split_ifs <;> linarith
    · have hmK := hm.trans hn'
      obtain ⟨h₃,h₄⟩ := hN m hmK q hq' h₁ h₂ j hj hd
      obtain ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅⟩ := hf (a+m*s) (z m) X Y N hX hM hq (hc m hmK) q h₁ h₄
        (J m) j (y (m+1)) h₃ (hy m hmK).2.1
        ((wide (le_max_left _ _) _).trans (hJ' m hmK _ h₃))
      exact ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)⟩
    · have h := hold m hm c d hc₁ hd₁ h₁ h₂ h₃ o ho' hs'
      rw [hCL]
      linarith
    · have hos : o.start ∈ J n := by
        have h₄ := hj o.first ⟨ho'.1.1,le_rfl,ho'.1.2.2.1⟩
        exact (Diameter.splice_start hY ho'.1) ▸ h₄
      have hnear := (hN n hn' q hq' h₁ (h₂.trans_lt h₃) o.start hos (by rw [hst]; simp)).1
      obtain ⟨hZ₁,hZ₂⟩ := hZ n hn'
      have hue : 1 ≤ if e n then u₁ else u₂ := by split_ifs <;> assumption
      have h := hn ε C D _ _ (z n) ν Y (Z n) (J n) q.1 q'.1 o hε hC hκ hD hue hZ₁ hZ₂ h₁ h₃.le
        ho' hj hnear
      refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hb.le)) h
      split_ifs <;> assumption

/-- For every path and every two of its used launches. A launch in the panel n that the
path meets in the tube comes in the middle part of the panel and lies in the box. -/
theorem grouped {D C u ε : ℝ} {ν : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ ν) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost κ D C u ν ∧ ρ = stepRange κ D C u ν ∧ 0 < L ∧ 0 < ρ ∧
      Ev κ fun U s =>
      ∀ (a E σ w : ℝ) (K : ℕ) (X Y : AxisZ) (N : Set (ℝ × Tag)) (J : ℕ → Set ℤ) (z : ℕ → ℝ)
        (y k : ℕ → ℤ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      (∀ n < K, U.Comparison ε C ν (a+n*s) s (z n) u X) →
      (∀ n < K, ∀ j : ℤ, |(j:ℝ)-z n| ≤ D*U.S.W s → siteWindow j (ρ*U.S.W s) ⊆ J n) →
      (∀ n < K, |(y n:ℝ)-z n| ≤ D*U.S.W s ∧ |(y (n+1):ℝ)-z n| ≤ D*U.S.W s) →
      (∀ n < K, ∀ q ∈ N, a+n*s ≤ q.1 → q.1 < a+n*s+s → ∀ j ∈ J n, |(j:ℝ)-q.2.1| ≤ 1 →
        |(j:ℝ)-z n| ≤ D*U.S.W s ∧ a+n*s+s/8 ≤ q.1 ∧ q.1+1+s/8 ≤ a+n*s+s) →
      (∀ j ≤ K, Best a s U.v J (y 0) j (y j) (k j) Y) →
      (∀ j ≤ K, |U.v*(j*s)-k j-target σ w K j| ≤ E) →
      ∀ (p : History) (n : ℕ) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ), Listed N p n q → p.Valid Y none →
        (∀ i ≤ n, m i < K ∧ a+m i*s ≤ (q i).1 ∧ (q i).1 < a+m i*s+s) →
        ∀ i j, i ≤ j → j ≤ n → Inside a s J K p (before (q i).1) (after (q j).1) →
          (-σ+w/K)*((m j:ℝ)-m i+1)-(2*E+2*(L*U.b s)) ≤
            (p.restrict (before (q i).1) (after (q j).1)).cost U.v := by
  obtain ⟨L₁,ρ₁,eL₁,eρ₁,hL₁,hρ₁,hf⟩ := finish_new (κ := κ) hD hu hC hκ hε cut
  obtain ⟨L₂,ρ₂,eL₂,eρ₂,hL₂,hρ₂,hg⟩ := old_link (κ := κ) hD hu hC hκ hε
  have hle : L₂ ≤ L₁ := by
    rw [eL₁,stepCost,← eL₂]
    linarith [κ.V_ge]
  refine ⟨max L₁ L₂,max ρ₁ ρ₂,by rw [max_eq_left hle,eL₁],by rw [eρ₁,eρ₂,max_self],by positivity,by
      positivity,?_⟩
  filter_upwards [hf,hg,big_ge κ.t₀] with ⟨U,s⟩ hf hg hs₀
  dsimp only at hf hg hs₀ ⊢
  intro a E σ w K X Y N J z y k hX hM hq hc hJ hy hN best near p n q m hl hp hm i j hij hj ho
  have hs := U.pos_of_ge hs₀
  have hb := U.b_pos s
  have hW := U.W_pos s
  have hY := cut Y hM.regular
  have wide {ρ' : ℝ} (h : ρ' ≤ max ρ₁ ρ₂) (j : ℤ) :
      siteWindow (j:ℝ) (ρ'*U.S.W s) ⊆ siteWindow j (max ρ₁ ρ₂*U.S.W s) :=
    fun x hx => le_trans hx (mul_le_mul_of_nonneg_right h hW.le)
  have self (x : ℤ) : x ∈ siteWindow (x:ℝ) (max ρ₁ ρ₂*U.S.W s) := by
    change |(x:ℝ)-x| ≤ _
    rw [sub_self,abs_zero]
    positivity
  have hi := hij.trans hj
  have hqq := hl.le hij hj
  have hle : before (q i).1 ≤ after (q j).1 :=
    (Interior.cyl_before hqq).trans (splice_before_lt_after _).le
  have hyJ (l : ℕ) (h : l < K) : y l ∈ J l ∧ y (l+1) ∈ J l :=
    ⟨hJ l h _ (hy l h).1 (self _),hJ l h _ (hy l h).2 (self _)⟩
  obtain ⟨hi₁,hi₂,hi₃⟩ := hm i hi
  obtain ⟨hj₁,hj₂,hj₃⟩ := hm j hj
  have hti := hl.hit i hi
  have htj := hl.hit j hj
  refine group_target hl hY hp hs best near hyJ hm hij hj ho ?_ ?_
  · -- from the rounded site to the first launch
    have hin := ho _ (.inl rfl) le_rfl hle (m i) hi₁ (Interior.cyl_before hi₂)
      (Interior.cyl_before hi₃.le)
    obtain ⟨h₁,h₂,-⟩ := hN _ hi₁ _ hti.1 hi₂ hi₃ _ hin
      (hti.site_near hY hp (.inl rfl) le_rfl (splice_before_lt_after _).le)
    have h₃ := hM.links cut hX hq (hg (a+m i*s) (z (m i)) X (cut X hX) (hc _ hi₁) (a+m i*s)
      ((q i).1-(a+m i*s)) le_rfl (by linarith) (by linarith) _ _ (hy _ hi₁).1 h₁)
    obtain ⟨r,⟨hr,hr'⟩,hr₁,hr₂,hr₃⟩ := h₃ _ rfl _ rfl
    rw [add_sub_cancel] at hr
    exact ⟨r,hr,fun b hb' => hJ _ hi₁ _ (hy _ hi₁).1 (wide (le_max_right _ _) _ (hr' b hb')),
      hr₁,hr₂,hr₃.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le)⟩
  · -- from the last launch to the next rounded site
    have hin := ho _ (.inr (.inl rfl)) hle le_rfl (m j) hj₁
      ((Interior.cyl_before hj₂).trans (splice_before_lt_after _).le) (after_le_before hj₃)
    obtain ⟨h₁,-,h₂⟩ := hN _ hj₁ _ htj.1 hj₂ hj₃ _ hin
      (htj.site_near hY hp (.inr (.inl rfl)) (splice_before_lt_after _).le le_rfl)
    obtain ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅⟩ := hf (a+m j*s) (z (m j)) X Y N hX hM hq (hc _ hj₁) (q j)
      hj₂ h₂ (J (m j)) _ (y (m j+1)) h₁ (hy _ hj₁).2
      ((wide (le_max_left _ _) _).trans (hJ _ hj₁ _ h₁))
    exact ⟨r,hr₁,hr₂,hr₃,hr₄,hr₅.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)⟩

/-- D is the size of the boxes and D' that of the tube, in units of W_s. -/
theorem tracked_target {D C u ε : ℝ} {ν : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ ν) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost κ D C u ν ∧ ρ = stepRange κ D C u ν ∧ 0 < L ∧ 0 < ρ ∧
      Ev κ fun U s =>
      ∀ (a D' A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ) (K : ℕ) (X Y : AxisZ) (N : Set (ℝ × Tag))
        (Z : ℕ → AxisZ) (J : ℕ → Set ℤ) (z : ℕ → ℝ) (y i : ℕ → ℤ) (e : ℕ → Bool)
        (W : ℝ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      -- the old cost estimates, for one panel and for all slabs of panels in the strip
      (∀ n < K, U.Comparison ε C ν (a+n*s) s (z n) u X) →
      (∀ m j i : ℕ, m+j < K → i < K →
        U.Comparison ε C ν (a+m*s) (((j:ℝ)+1)*s) (z i) u X) →
      -- the tube, the rounded sites and the boxes
      0 < D' → (∀ n < K, J n ⊆ siteWindow (z n) (D'*U.S.W s)) →
      (∀ n < K, ∀ j : ℤ, |(j:ℝ)-z n| ≤ D*U.S.W s → siteWindow j (ρ*U.S.W s) ⊆ J n) →
      (∀ n < K, |(y n:ℝ)-z n| ≤ D*U.S.W s ∧ |(y (n+1):ℝ)-z n| ≤ D*U.S.W s ∧
        |(i n:ℝ)-z n| ≤ D*U.S.W s ∧ siteWindow (i n) w ⊆ J n) →
      (∀ n < K, ∀ q ∈ N, a+n*s ≤ q.1 → q.1 < a+n*s+s → ∀ j ∈ J n, |(j:ℝ)-q.2.1| ≤ 1 →
        |(j:ℝ)-z n| ≤ D*U.S.W s ∧ q.1+1+s/8 ≤ a+n*s+s) →
      -- the return and the cost estimates after the change of one panel
      (∀ n < K, Return U.v (a+n*s+3*s/8) (s/4) w ((if e n then H₁ else H₂)*U.b s) (i n) Y) →
      1 ≤ u₁ → 1 ≤ u₂ →
      (∀ n < K, U.Comparison ε C ν (a+n*s) s (z n) (if e n then u₁ else u₂) (Z n) ∧
        ∀ r ∈ Icc (a+n*s) (a+n*s+s), ∀ t : Tag, t.1 ∈ J n →
          (Launch Y r t ↔ Launch (Z n) r t)) →
      -- the constants
      exitError κ D' C u ν+3 ≤ A → exitError κ D C u₁ ν+3 ≤ R₁ →
      exitError κ D C u₂ ν+3 ≤ R₂ → 20*R₁ ≤ R₂ → 2*A+L ≤ H₁ → H₁ ≤ H₂ → 10*R₁+L ≤ H₂ →
      L+4*A ≤ R₁ → 0 ≤ A →
      -- the targets and the test
      0 < K → (∀ n < K, (J n).Finite) → |W| ≤ R₁*U.b s*K →
      (∀ j < K, (e j = true ↔ Reach a s U.v J (y 0) j (y j) ⌈U.v*(j*s)-target (4*R₁*U.b s) W K j⌉
          Y)) →
        ∃ k : ℕ → ℤ, (∀ j ≤ K, Best a s U.v J (y 0) j (y j) (k j) Y) ∧
          ∀ j ≤ K, |U.v*(j*s)-k j-target (4*R₁*U.b s) W K j| ≤ 3*R₂*U.b s := by
  obtain ⟨L₁,ρ₁,eL,eρ,hL,hρ,ht⟩ := tuned (κ := κ) hD hu hC hκ hε cut
  obtain ⟨A₀,ρ₂,-,eρ₂,hA₀,-,hl⟩ := old_link (κ := κ) hD hu hC hκ hε
  refine ⟨L₁,ρ₁,eL,eρ,hL,hρ,?_⟩
  filter_upwards [ht,hl,big_ge κ.t₀] with ⟨U,s⟩ ht hl hs₀
  dsimp only at ht hl hs₀ ⊢
  intro a D' A u₁ u₂ H₁ H₂ R₁ R₂ w K X Y N Z J z y i e W hX hM hq hc hc' hD' hJ hJ' hy hN hr hu₁
    hu₂ hZ hA hR₁ hR₂ hR hH₁ hH hH₂ hL' hA' hK hfin hW lev
  have hs := U.pos_of_ge hs₀
  obtain ⟨k,hk⟩ := best_all (v := U.v) hM.regular (cut Y hM.regular) hs hfin (y := y)
    fun m hm => ⟨A₀*U.b s,by
      obtain ⟨h₁,h₂,-,-⟩ := hy m hm
      have h₃ := hM.links cut hX hq (hl (a+m*s) (z m) X (cut X hX) (hc m hm) (a+m*s) s le_rfl
        le_rfl (by linarith) (y m) (y (m+1)) h₁ h₂)
      intro x hx x' hx'
      obtain ⟨p,⟨hp,hj⟩,hp'⟩ := h₃ x hx x' hx'
      exact ⟨p,⟨hp,fun c hc => hJ' m hm _ h₁ (by rw [eρ,← eρ₂]; exact hj c hc)⟩,hp'⟩⟩
  exact ⟨k,hk,ht a D' A u₁ u₂ H₁ H₂ R₁ R₂ w K X Y N Z J z y k i e _ hX hM hq hc hc' hD' hJ hJ' hy hN
    hr hu₁ hu₂ hZ hA hR₁ hR₂ hR hH₁ hH hH₂ hL' hA' (by simp [target])
    (fun j _ => target_step hK hW j) hk lev⟩

end TetrominoDeposition.Mix.Strip
