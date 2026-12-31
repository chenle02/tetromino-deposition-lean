/-
Le Chen. X09: both conclusions for one system of clocks, from the single changes of the boxes,
the tests of the levels and the old cost estimates. The numbers are collected in two lists.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Tracked
public import TetrominoDeposition.Shells.Lines.OnGrid
public import TetrominoDeposition.Shells.Lines.Follow
public import TetrominoDeposition.Shells.Lines.Joint

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

/-- The numbers for the tracking of the targets. D' is the size of the tube, u₁, H₁ and u₂, H₂
the parameters of the two levels, R₁ and R₂ their errors. -/
structure Levels (S : Scales) (F : Shape) (w C u : ℝ) (κ : ℕ)
    (D₁ D' A u₁ u₂ H₁ H₂ R₁ R₂ : ℝ) : Prop where
  one₁ : 1 ≤ u₁
  one₂ : 1 ≤ u₂
  old : exitError S D' C u κ+3 ≤ A
  low : exitError S D₁ C u₁ κ+3 ≤ R₁
  high : exitError S D₁ C u₂ κ+3 ≤ R₂
  far : 20*R₁ ≤ R₂
  gain₁ : 2*A+stepCost S F D₁ C u w κ ≤ H₁
  gain : H₁ ≤ H₂
  gain₂ : 10*R₁+stepCost S F D₁ C u w κ ≤ H₂
  link : stepCost S F D₁ C u w κ+4*A ≤ R₁
  nonneg : 0 ≤ A

/-- The numbers for the two conclusions. The strip has K panels of length s = r t. -/
structure Sized (S : Scales) (F : Shape) (w C u : ℝ) (κ : ℕ) (d D δ e H D₁ R₀ : ℝ) (K : ℕ)
    (r s t g s₀ E R β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M : ℝ) : Prop where
  posr : 0 < r
  posd : 0 < d
  strip : d ≤ 1
  post : 0 < t
  posK : 0 < K
  step : s = r*t
  full : K*t = d
  posD : 0 ≤ D
  apart : 2*g < δ
  box : 0 ≤ R₀
  size : R₀+1 ≤ D₁
  room : (D₁+stepRange S F D₁ C u κ+1)*S.W s ≤ g*S.W r
  room' : (D₁+1+1)*S.W s ≤ g*S.W r
  save : 4*R*S.B s*K = s₀*S.B r
  one : 1 ≤ R
  posG : 0 ≤ G
  low : exitError S D₁ C u κ+3 ≤ R
  wide : ∀ j : ℕ, exitError S (wider S F D₁ C u (G*S.B r/S.B (((j:ℝ)+1)*s)) κ) C u κ+3 ≤ R
  small₁ : R*S.B s ≤ κ₁*S.B r
  small : R*S.B s ≤ S.B r
  outer : ∀ j : ℕ, 3*R*S.B s*j ≤ (G+1)*S.B r →
    ((j:ℝ)+1)*s ≤ τ*r ∧ S.B (((j:ℝ)+1)*s) ≤ β*S.B r
  posβ : 0 < β₂
  posδ : 0 ≤ δ₁
  small₂ : 7*R*S.B s ≤ κ₂*S.B r
  near : (R₀+1)*S.W s ≤ ρ₁*S.W r
  gap : δ₁*S.W r+1 ≤ (g-2*D*t-ρ₁-D*(θ*d+t))*S.W r
  short : ∀ j : ℕ, (j:ℝ) < θ*K → S.B (((j:ℝ)+1)*s) ≤ β₂*S.B r
  long : (M+κ₂)*S.B r ≤ 3*R*(θ*K)*S.B s
  away : M+κ₂ ≤ δ₁/(2*F.C*β₂)
  posρ : 0 ≤ 2*(2*F.C*(G*β+2*(κ₁*(G+2*κ₁))))
  posτ : 0 ≤ τ
  posA : 0 ≤ 2*E+2*(stepCost S F D₁ C u w κ*S.B s)
  posH : 0 ≤ H
  cheap : H*S.B r+R*S.B s+(D*S.B r+(2*E+2*(stepCost S F D₁ C u w κ*S.B s))) ≤ G*S.B r
  gains : H*S.B r+2*(R*S.B s)+2*(D*S.B r+(2*E+2*(stepCost S F D₁ C u w κ*S.B s))) < M*S.B r
  ends : τ ≤ e
  close : 2*(2*F.C*(G*β+2*(κ₁*(G+2*κ₁))))+(g+D*t)+D*τ ≤ e
  cost : D*S.B r*(2*τ/d)+(2*E+2*(stepCost S F D₁ C u w κ*S.B s))+2*(R*S.B s) ≤ e*S.B r
  -- for the first conclusion
  sites : D+1 ≤ D₁
  tube_near : g+D*t ≤ e
  offset : 4*D ≤ s₀
  error : E ≤ e*S.B r

/-- The rounded site of the line at the face of the panel j. -/
def face (S : Scales) (r d t : ℝ) (l : Datum) (j : ℕ) : ℤ := round (S.W r*l.at d (j*t))

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

theorem both_on_grid (hS : S.Physical v) (hF : F.Valid S v B₀) {D₁ C u ε : ℝ} {κ : ℕ}
    (hD₁ : 0 < D₁) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∀ᶠ s : ℝ in atTop,
      ∀ (a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ) (K k₀ : ℕ)
        (l : Fin k₀ → Datum) (X Y : AxisZ) (N : Set (ℝ × Tag)) (Z : Fin k₀ → ℕ → AxisZ)
        (c : Fin k₀ → ℕ → ℤ) (b : Fin k₀ → ℕ → Bool),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      Sized S F (v 0) C u κ d D δ e H D₁ R₀ K r s t g s₀ (3*R₂*S.B s) R₁ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M →
      Levels S F (v 0) C u κ D₁ (g/t+1) A u₁ u₂ H₁ H₂ R₁ R₂ → w ≤ R₀ → Allowed D δ d l →
      (∀ q ∈ N, ∃ i, ∃ n < K, a+n*s+3*s/8 ≤ q.1 ∧ q.1 ≤ a+n*s+5*s/8 ∧
        |(q.2.1:ℝ)-cen S r s d t (l i) n| ≤ R₀*S.W s) →
      -- the old estimates
      (∀ i, ∀ m j n : ℕ, m+j < K → n < K →
        CostComparison S (v 0) F ε C κ (a+m*s) (((j:ℝ)+1)*s) (cen S r s d t (l i) n) u X) →
      -- the single changes
      (∀ i, ∀ n < K, |(c i n:ℝ)-cen S r s d t (l i) n| ≤ 1 ∧
        Return (v 0) (a+n*s+3*s/8) (s/4) (w*S.W s) ((if b i n then H₁ else H₂)*S.B s) (c i n)
          (Z i n) ∧
        CostComparison S (v 0) F ε C κ (a+n*s) s (cen S r s d t (l i) n)
          (if b i n then u₁ else u₂) (Z i n) ∧
        ∀ x ∈ Icc (a+n*s) (a+n*s+s), ∀ z : Tag, z.1 ∈ tube (S.W r) g d t (l i) n →
          (Launch Y x z ↔ Launch (Z i n) x z)) →
      -- the levels
      (∀ i, ∀ j < K, (b i j = true ↔ Reach a s (v 0) (tube (S.W r) g d t (l i))
        (face S r d t (l i) 0) j (face S r d t (l i) j)
        ⌈v 0*(j*s)-target (4*R₁*S.B s) ((l i).2.2*S.B r) K j⌉ Y)) →
        (∀ i, Follows S (v 0) a r d e s₀ (l i) Y) ∧ Single S (v 0) a r d e s₀ H l N Y := by
  obtain ⟨L₁,ρ,eL,eρ,-,-,ht⟩ := tracked_target hS hF hD₁ hu hC hκ hε cut
  obtain ⟨L₂,ρ₂,eL₂,eρ₂,-,-,hg⟩ := single_on_grid hS hF hD₁ hu hC hκ hε cut
  subst eL eρ eL₂ eρ₂
  have hWe : ∀ᶠ s : ℝ in atTop, 1 ≤ S.W s := by
    filter_upwards [Selected.Rally.grows hS] with s hs
    have : S.W s = S.B s*S.B s := by simp [Scales.W,Variables.width,sq]
    rw [this]
    exact one_le_mul_of_one_le_of_one_le hs hs
  filter_upwards [ht,hg,eventually_ge_atTop S.t₀,eventually_ge_atTop (4:ℝ),hWe]
    with s ht hg hs₀ hs₄ hW₁
  intro a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w K k₀ l X Y N Z c b
    hX hM hq hz hl hw hA hN hold hnew hlev
  have hs : 0 < s := by linarith
  have hW : 0 < S.W s := by linarith
  have hKr : (0:ℝ) < K := Nat.cast_pos.mpr hz.posK
  have hsr : s ≤ r := by
    have h₁ : t ≤ K*t := le_mul_of_one_le_left hz.post.le (by exact_mod_cast hz.posK)
    rw [hz.step]
    exact mul_le_of_le_one_right hz.posr.le (h₁.trans (hz.full.le.trans hz.strip))
  have hWt := width_ratio hS hs₀ hsr hz.step
  have hWr : 0 < S.W r := hS.W_pos hz.posr
  have hB : 0 < S.B r := hS.pos r hz.posr
  have hg₀ : 0 < g := by
    have h₁ : 0 < g*S.W r := lt_of_lt_of_le (mul_pos (by linarith) hW) hz.room'
    exact pos_of_mul_pos_left h₁ hWr.le
  have hsite : ∀ i, ∀ n < K, |(face S r d t (l i) n:ℝ)-cen S r s d t (l i) n| ≤ D₁*S.W s ∧
      |(face S r d t (l i) (n+1):ℝ)-cen S r s d t (l i) n| ≤ D₁*S.W s := by
    intro i n _
    have h₁ := mul_le_mul_of_nonneg_right hz.sites hW.le
    have ht := hz.post
    exact ⟨(slot_site hW₁ hWr.le hWt hz.posd (hA.1 i).2.2.1 hz.posD le_rfl (by linarith)).trans h₁,
      (slot_site hW₁ hWr.le hWt hz.posd (hA.1 i).2.2.1 hz.posD (by push_cast; linarith)
        (by push_cast; linarith)).trans h₁⟩
  have hwin : ∀ (i : Fin k₀) (n : ℕ) (x ρ' : ℝ), ρ' ≤ D₁ → |x-cen S r s d t (l i) n| ≤ 1 →
      siteWindow x (ρ'*S.W s) ⊆ tube (S.W r) g d t (l i) n := by
    intro i n x ρ' hρ' hx
    refine slot_inner (D' := 1) hW (le_trans ?_ hz.room') (by rw [one_mul]; exact hx.trans hW₁)
    exact mul_le_mul_of_nonneg_right (by linarith) hW.le
  have track := fun i => ht a (g/t+1) A u₁ u₂ H₁ H₂ R₁ R₂ (w*S.W s) K X Y N (Z i)
    (tube (S.W r) g d t (l i)) (cen S r s d t (l i)) (face S r d t (l i)) (c i) (b i)
    ((l i).2.2*S.B r) hX hM hq
    (fun n hn => by simpa using hold i n 0 n hn hn)
    (fun m j n hm hn => hold i m j n hm hn)
    (add_pos (div_pos hg₀ hz.post) one_pos)
    (fun n _ => slot_tube hW hz.post hWt hg₀.le)
    (fun n _ j hj => slot_inner hW hz.room hj)
    (fun n hn => ⟨(hsite i n hn).1,(hsite i n hn).2,
      (hnew i n hn).1.trans (by nlinarith [hz.size,hz.box]),
      hwin i n _ _ (by linarith [hz.size]) (hnew i n hn).1⟩)
    (fun n hn q hq h₁ h₂ j hj hjq => by
      obtain ⟨i',m,hm,h₃,h₄,h₅⟩ := hN q hq
      obtain rfl : n = m := by
        have h₆ : (n:ℝ) < m+1 := by
          refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
          linarith
        have h₇ : (m:ℝ) < n+1 := by
          refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
          linarith
        have h₈ : n < m+1 := by exact_mod_cast h₆
        have h₉ : m < n+1 := by exact_mod_cast h₇
        omega
      have hin : (n:ℝ)*t ∈ Icc 0 d := by
        refine ⟨mul_nonneg n.cast_nonneg hz.post.le,?_⟩
        rw [← hz.full]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hz.post.le
      obtain rfl := slot_apart hW₁ hWr hz.apart hz.posd hA hin (D' := R₀)
        ((mul_le_mul_of_nonneg_right (by linarith [hz.size]) hW.le).trans hz.room') hj hjq h₅
      refine ⟨?_,by linarith⟩
      have h₆ := abs_sub_le (j:ℝ) q.2.1 (cen S r s d t (l i) n)
      nlinarith [mul_le_mul_of_nonneg_right hz.size hW.le])
    (fun n hn => return_agree (fun x hx z hz' => ((hnew i n hn).2.2.2 x
      ⟨by linarith [hx.1],by linarith [hx.2]⟩ z
        (hwin i n _ _ (by linarith [hz.size]) (hnew i n hn).1 hz')).symm) (hnew i n hn).2.1)
    hl.one₁ hl.one₂ (fun n hn => (hnew i n hn).2.2)
    hl.old hl.low hl.high hl.far hl.gain₁ hl.gain hl.gain₂ hl.link hl.nonneg hz.posK
    (fun n _ => window_finite _ _)
    (by
      rw [abs_mul,abs_of_pos hB]
      have h₁ := mul_le_mul_of_nonneg_right (hA.1 i).2.2.2 hB.le
      have h₂ := mul_le_mul_of_nonneg_right hz.offset hB.le
      linarith [hz.save])
    (hlev i)
  choose k hk hnear using track
  refine ⟨fun i => ?_,?_⟩
  · refine (hk i K le_rfl).follows (cut Y hM.regular) hz.posr hWr hz.posd hz.post hz.posK hz.step
      hz.full (hA.1 i).2.2.1 hz.posD hz.tube_near ?_ ?_ (hnear i K le_rfl) hz.save hz.error
    · simp [face,Datum.at]
    · simp [face,Datum.at,hz.full,hz.posd.ne']
  · exact hg a r d t g D δ e s₀ H _ R₁ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M R₀ K k₀ l X Y N _ k hX hM hq
      hz.posr hz.posd hz.post hz.posK hz.step hz.full hz.posD hA hz.apart hz.box hz.size hz.room
      hz.room' hN (fun i n j hj => ⟨hold i n j n hj (by omega),hold i n j (n+j) hj hj⟩) hsite hk hnear
      hz.save hz.one hz.posG hz.low hz.wide hz.small₁ hz.small hz.outer hz.posβ hz.posδ hz.small₂
      hz.near hz.gap hz.short hz.long hz.away hz.posρ hz.posτ hz.posA hz.posH hz.cheap hz.gains
      hz.ends hz.close hz.cost

end TetrominoDeposition.Shells.Lines
