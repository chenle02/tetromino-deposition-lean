/-
Le Chen. L:mix-a71: one strip on the grid: both conclusions for one
change of the clocks. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Middle
public import TetrominoDeposition.Shells.Lines.Realized

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ Tag)
open Shells Shells.Lines
open Diameter (splice_before_lt_after)

variable {κ : Const}

/-- R₀ is the size of the boxes, D₁ the size for which the old estimates are used. -/
theorem single_on_grid {D₁ C u ε : ℝ} {ν : ℕ}
    (hD₁ : 0 < D₁) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ ν) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost κ D₁ C u ν ∧ ρ = stepRange κ D₁ C u ν ∧ 0 < L ∧ 0 < ρ ∧
      Ev κ fun U s =>
      ∀ (a r d t g D δ e s₀ H E R β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M R₀ : ℝ) (K k₀ : ℕ)
        (l : Fin k₀ → Datum) (X Y : AxisZ) (N : Set (ℝ × Tag)) (y k : Fin k₀ → ℕ → ℤ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      -- the grid
      0 < r → 0 < d → 0 < t → 0 < K → s = r*t → K*t = d → 0 ≤ D → Allowed D δ d l → 2*g < δ →
      0 ≤ R₀ → R₀+1 ≤ D₁ → (D₁+ρ+1)*U.S.W s ≤ g*U.S.W r → (D₁+1+1)*U.S.W s ≤ g*U.S.W r →
      -- the added launches are in the boxes
      (∀ q ∈ N, ∃ i, ∃ n < K, a+n*s+3*s/8 ≤ q.1 ∧ q.1 ≤ a+n*s+5*s/8 ∧
        |(q.2.1:ℝ)-cen U.S r s d t (l i) n| ≤ R₀*U.S.W s) →
      -- the old estimates
      (∀ i, ∀ n j : ℕ, n+j < K →
        U.Comparison ε C ν (a+n*s) (((j:ℝ)+1)*s) (cen U.S r s d t (l i) n) u X ∧
        U.Comparison ε C ν (a+n*s) (((j:ℝ)+1)*s) (cen U.S r s d t (l i) (n+j)) u X) →
      -- the tracked least costs
      (∀ i, ∀ n < K, |(y i n:ℝ)-cen U.S r s d t (l i) n| ≤ D₁*U.S.W s ∧
        |(y i (n+1):ℝ)-cen U.S r s d t (l i) n| ≤ D₁*U.S.W s) →
      (∀ i, ∀ j ≤ K, Best a s U.v (tube (U.S.W r) g d t (l i)) (y i 0) j (y i j) (k i j) Y) →
      (∀ i, ∀ j ≤ K,
        |U.v*(j*s)-k i j-target (4*R*U.b s) ((l i).2.2*U.b r) K j| ≤ E) →
      -- the constants of the outside parts
      4*R*U.b s*K = s₀*U.b r → 1 ≤ R → 0 ≤ G → exitError κ D₁ C u ν+3 ≤ R →
      (∀ j : ℕ, exitError κ (wider κ D₁ C u (G*U.b r/U.b (((j:ℝ)+1)*s)) ν) C u ν+3 ≤ R) →
      R*U.b s ≤ κ₁*U.b r → R*U.b s ≤ U.b r →
      (∀ j : ℕ, 3*R*U.b s*j ≤ (G+1)*U.b r →
        ((j:ℝ)+1)*s ≤ τ*r ∧ U.b (((j:ℝ)+1)*s) ≤ β*U.b r) →
      -- the constants of the parts between
      0 < β₂ → 0 ≤ δ₁ → 7*R*U.b s ≤ κ₂*U.b r → (R₀+1)*U.S.W s ≤ ρ₁*U.S.W r →
      δ₁*U.S.W r+1 ≤ (g-2*D*t-ρ₁-D*(θ*d+t))*U.S.W r →
      (∀ j : ℕ, (j:ℝ) < θ*K → U.b (((j:ℝ)+1)*s) ≤ β₂*U.b r) →
      (M+κ₂)*U.b r ≤ 3*R*(θ*K)*U.b s → M+κ₂ ≤ δ₁/(2*κ.C*β₂) →
      -- the constants of the conclusion
      let ρ₂ := 2*(2*κ.C*(G*β+2*(κ₁*(G+2*κ₁))))
      let A := 2*E+2*(L*U.b s)
      0 ≤ ρ₂ → 0 ≤ τ → 0 ≤ A → 0 ≤ H → H*U.b r+R*U.b s+(D*U.b r+A) ≤ G*U.b r →
      H*U.b r+2*(R*U.b s)+2*(D*U.b r+A) < M*U.b r → τ ≤ e → ρ₂+(g+D*t)+D*τ ≤ e →
      D*U.b r*(2*τ/d)+A+2*(R*U.b s) ≤ e*U.b r →
        SingleLine (U.S.W r) (U.b r) U.v a r d e s₀ H l N Y := by
  obtain ⟨L,ρ,eL,eρ,hL,hρ,hg⟩ := grouped (κ := κ) hD₁ hu hC hκ hε cut
  refine ⟨L,ρ,eL,eρ,hL,hρ,?_⟩
  filter_upwards [hg,between_dear,outside,ev_width,big_ge κ.t₀,
    ev_ge (show (0:ℝ) ≤ 4 by norm_num)] with ⟨U,s⟩ hg hb ho hW hs₀ hs₄
  dsimp -zeta only at hg hb ho hW hs₀ hs₄ ⊢
  intro a r d t g D δ e s₀ H E R β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M R₀ K k₀ l X Y N y k hX hM hq hr hd ht hK
    hst hKt hD hl hgδ hR₀ hR₁ hin hap hN hO hy best track hσ hR hG hR₂ hwide hκ₁ hRB hfit hβ₂ hδ₁
    hκ₂ hρ₁ hfar hsc long short ρ₂ A hρ₂ hτ hA hH hGe hMs hτe hee hcost p hp hf₀ hf₁ hused hpc
  have hs := U.pos_of_ge hs₀
  have hWs : 0 < U.S.W s := zero_lt_one.trans_le hW
  have hWr := U.W_pos r
  have hBr := U.b_pos r
  have hBs := U.b_pos s
  have cX := cut X hX
  have cY := cut Y hM.regular
  have hend : (K:ℝ)*s = d*r := by rw [hst,← hKt]; ring
  have hpan {n : ℕ} (hn : n < K) : (n:ℝ)*t ∈ Icc 0 d := by
    refine ⟨by positivity,?_⟩
    rw [← hKt]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) ht.le
  -- a site of a tube next to a launch of a box is in the tube of the same line
  have same {i j : Fin k₀} {n : ℕ} (hn : n < K) {x z : ℤ} (hx : x ∈ tube (U.S.W r) g d t (l i) n)
      (hxz : |(x:ℝ)-z| ≤ 1) (hz : |(z:ℝ)-cen U.S r s d t (l j) n| ≤ R₀*U.S.W s) : i = j :=
    slot_apart hW hWr hgδ hd hl (hpan hn) hap hx hxz
      (hz.trans (mul_le_mul_of_nonneg_right (by linarith) hWs.le))
  have near {z : ℝ} {x : ℤ} {c : ℝ} (hxz : |(x:ℝ)-z| ≤ 1) (hz : |z-c| ≤ R₀*U.S.W s) :
      |(x:ℝ)-c| ≤ D₁*U.S.W s := by
    have h₁ := abs_sub_le (x:ℝ) z c
    have h₂ := mul_le_mul_of_nonneg_right hR₁ hWs.le
    linarith
  -- the list of the used launches with their boxes
  obtain ⟨n,q,h⟩ := hM.listed_uses hp hused
  have : Nonempty (Fin k₀) := by
    obtain ⟨w,hw,-⟩ := hused
    exact ⟨(hN w hw).choose⟩
  choose! i₀ m₀ hm₀ hlo hhi hbox using hN
  have mem (j : ℕ) (hj : j ≤ n) : q j ∈ N := (h.hit j hj).1
  set m : ℕ → ℕ := fun j => m₀ (q j) with hmdef
  have hm : ∀ j ≤ n, m j < K ∧ a+m j*s ≤ (q j).1 ∧ (q j).1 < a+m j*s+s := fun j hj =>
    ⟨hm₀ _ (mem j hj),by linarith [hlo _ (mem j hj)],by linarith [hhi _ (mem j hj)]⟩
  have site₀ (j : ℕ) (hj : j ≤ n) : p.site (before (q j).1) = (q j).2.1 := (h.hit j hj).2.2.2
  have hlayer (j : ℕ) : before (q j).1 ≤ after (q j).1 := (Diameter.splice_before_lt_after _).le
  have a₀ (j : ℕ) (hj : j ≤ n) :
      |(p.site (before (q j).1):ℝ)-cen U.S r s d t (l (i₀ (q j))) (m j)| ≤ D₁*U.S.W s :=
    near ((h.hit j hj).site_near cY hp (.inl rfl) le_rfl (hlayer j)) (hbox _ (mem j hj))
  have a₁ (j : ℕ) (hj : j ≤ n) :
      |(p.site (after (q j).1):ℝ)-cen U.S r s d t (l (i₀ (q j))) (m j)| ≤ D₁*U.S.W s :=
    near ((h.hit j hj).site_near cY hp (.inr (.inl rfl)) (hlayer j) le_rfl) (hbox _ (mem j hj))
  have hmK := (hm n le_rfl).1
  have hcast : ((K-m n-1:ℕ):ℝ) = (K:ℝ)-m n-1 := by
    rw [Nat.sub_sub,Nat.cast_sub hmK]; push_cast; ring
  have hO₀ := (hO (i₀ (q 0)) 0 (m 0) (by rw [zero_add]; exact (hm 0 n.zero_le).1)).2
  rw [zero_add,Nat.cast_zero,zero_mul,add_zero] at hO₀
  have hO₁ := (hO (i₀ (q n)) (m n) (K-m n-1) (by omega)).1
  obtain ⟨⟨low₀,low₁⟩,out₀,out₁⟩ := ho ε C D₁ u a _ _ r d R β κ₁ G τ ν K n X Y N p q m hε hC hκ
    hD₁ hu cX cY hM h hp hf₀ hf₁ hend hm hO₀ hO₁ (a₀ 0 n.zero_le) (a₁ n le_rfl) hBr hR hG hR₂
    hwide hκ₁ hRB hfit
  refine listed_single U h cY hp hr hWr hBr hd ht hK hst hKt hD hl hσ hf₀ hf₁ hm (A := A) (O :=
      R*U.b s)
    (M := M*U.b r) (ρ := ρ₂) (τ := τ) hρ₂ hτ ?_ ?_ ?_ ?_ low₀ low₁
    (fun hc => out₀ (hc.trans hGe)) (fun hc => out₁ (hc.trans hGe)) hMs hτe hee hcost hpc
  · have h₁ : 0 ≤ H*U.b r := mul_nonneg hH hBr.le
    have h₂ : 0 ≤ D*U.b r := mul_nonneg hD hBr.le
    have h₃ : 0 ≤ R*U.b s := by positivity
    linarith
  · -- a group in one tube
    intro i j hij hj z hz
    refine hg a E (4*R*U.b s) ((l z).2.2*U.b r) K X Y N (tube (U.S.W r) g d t (l z))
      (cen U.S r s d t (l z)) (y z) (k z) hX hM hq (fun n' hn' => ?_) (fun n' _ x hx =>
        slot_inner hWs hin hx) (hy z) (fun n' hn' w hw h₁ h₂ x hx hxw => ?_) (best z) (track z)
      p n q m h hp hm i j hij hj hz
    · have := (hO z n' 0 hn').1
      rwa [Nat.cast_zero,zero_add,one_mul] at this
    · have e₁ : m₀ w = n' := by
        refine (panel_unique (a := a) (u := w.1) hs ?_ ?_ ?_ ?_).symm.trans rfl
        all_goals linarith [hlo w hw,hhi w hw]
      have hb' := hbox w hw
      rw [e₁] at hb'
      have e₂ := same hn' hx hxw hb'
      have h₃ := hhi w hw
      have h₄ := hlo w hw
      rw [e₁] at h₃ h₄
      exact ⟨near hxw (e₂ ▸ hb'),by linarith,by linarith⟩
  · -- one launch is in one tube
    intro j hj
    refine ⟨i₀ (q j),(h.hit j hj).inside cY hp hs (m := m j) (by linarith [hlo _ (mem j hj)])
      (by linarith [hhi _ (mem j hj)]) ?_⟩
    have h₁ := slot_inner (S := U.S) (r := r) (s := s) (d := d) (t := t) (l := l (i₀ (q j)))
      (m := m j) (g := g) (D' := D₁) (ρ := 1) hWs hap (x := ((q j).2.1:ℝ))
      ((hbox _ (mem j hj)).trans (mul_le_mul_of_nonneg_right (by linarith) hWs.le))
    refine fun x hx => h₁ ?_
    have h₂ : |(x:ℝ)-(q j).2.1| ≤ 1 := hx
    change |(x:ℝ)-(q j).2.1| ≤ 1*U.S.W s
    linarith
  · -- a part that leaves the tube
    intro j hj z hz hleave
    have hmem := mem (j+1) hj
    have hmm : m j ≤ m (j+1) := h.panel_le hs hm j.le_succ hj
    have hlt : m j+(m (j+1)-m j) < K := by
      rw [Nat.add_sub_cancel' hmm]
      exact (hm (j+1) hj).1
    have e₂ : z = i₀ (q (j+1)) := by
      refine same (hm (j+1) hj).1 hz ?_ (hbox _ hmem)
      rw [site₀ (j+1) hj]
      simp
    have b₁ := (hO (i₀ (q j)) (m j) (m (j+1)-m j) hlt).1
    have b₂ := (hO z (m j) (m (j+1)-m j) hlt).2
    rw [Nat.add_sub_cancel' hmm] at b₂
    refine hb ε C D₁ D u a _ _ r d t g ρ₁ R δ₁ β₂ θ κ₂ M ν K n j X Y N p q m (l z) hε hC hκ hD₁ hu
        cX
      cY hM h hp hr hd ht hst hKt (hl.1 z).2.2.1 hD hm hj b₁ b₂ (a₁ j hj.le)
      (e₂ ▸ a₀ (j+1) hj) ?_ hR₂ hβ₂ hδ₁ hκ₂ hfar hsc long short hleave
    have h₁ := hbox _ hmem
    rw [← e₂,← site₀ (j+1) hj] at h₁
    have h₂ := slot_near (S := U.S) (r := r) (d := d) (t := t) (l := l z) (m := m (j+1)) hWs
    rw [abs_sub_comm] at h₂
    have h₃ := abs_sub_le (p.site (before (q (j+1)).1):ℝ) (cen U.S r s d t (l z) (m (j+1)))
      (U.S.W r*(l z).at d (m (j+1)*t))
    unfold cen at h₁ h₃
    linarith

/-- The numbers for the tracking of the targets. D' is the size of the tube, u₁, H₁ and u₂, H₂
the parameters of the two levels, R₁ and R₂ their errors. -/
structure Levels (κ : Const) (C u : ℝ) (ν : ℕ)
    (D₁ D' A u₁ u₂ H₁ H₂ R₁ R₂ : ℝ) : Prop where
  one₁ : 1 ≤ u₁
  one₂ : 1 ≤ u₂
  old : exitError κ D' C u ν+3 ≤ A
  low : exitError κ D₁ C u₁ ν+3 ≤ R₁
  high : exitError κ D₁ C u₂ ν+3 ≤ R₂
  far : 20*R₁ ≤ R₂
  gain₁ : 2*A+stepCost κ D₁ C u ν ≤ H₁
  gain : H₁ ≤ H₂
  gain₂ : 10*R₁+stepCost κ D₁ C u ν ≤ H₂
  link : stepCost κ D₁ C u ν+4*A ≤ R₁
  nonneg : 0 ≤ A

/-- The numbers for the two conclusions. The strip has K panels of length s = r t. -/
structure Sized (U : Units κ) (C u : ℝ) (ν : ℕ) (d D δ e H D₁ R₀ : ℝ) (K : ℕ)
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
  room : (D₁+stepRange κ D₁ C u ν+1)*U.S.W s ≤ g*U.S.W r
  room' : (D₁+1+1)*U.S.W s ≤ g*U.S.W r
  save : 4*R*U.b s*K = s₀*U.b r
  one : 1 ≤ R
  posG : 0 ≤ G
  low : exitError κ D₁ C u ν+3 ≤ R
  wide : ∀ j : ℕ, exitError κ (wider κ D₁ C u (G*U.b r/U.b (((j:ℝ)+1)*s)) ν) C u ν+3 ≤ R
  small₁ : R*U.b s ≤ κ₁*U.b r
  small : R*U.b s ≤ U.b r
  outer : ∀ j : ℕ, 3*R*U.b s*j ≤ (G+1)*U.b r →
    ((j:ℝ)+1)*s ≤ τ*r ∧ U.b (((j:ℝ)+1)*s) ≤ β*U.b r
  posβ : 0 < β₂
  posδ : 0 ≤ δ₁
  small₂ : 7*R*U.b s ≤ κ₂*U.b r
  near : (R₀+1)*U.S.W s ≤ ρ₁*U.S.W r
  gap : δ₁*U.S.W r+1 ≤ (g-2*D*t-ρ₁-D*(θ*d+t))*U.S.W r
  short : ∀ j : ℕ, (j:ℝ) < θ*K → U.b (((j:ℝ)+1)*s) ≤ β₂*U.b r
  long : (M+κ₂)*U.b r ≤ 3*R*(θ*K)*U.b s
  away : M+κ₂ ≤ δ₁/(2*κ.C*β₂)
  posρ : 0 ≤ 2*(2*κ.C*(G*β+2*(κ₁*(G+2*κ₁))))
  posτ : 0 ≤ τ
  posA : 0 ≤ 2*E+2*(stepCost κ D₁ C u ν*U.b s)
  posH : 0 ≤ H
  cheap : H*U.b r+R*U.b s+(D*U.b r+(2*E+2*(stepCost κ D₁ C u ν*U.b s))) ≤ G*U.b r
  gains : H*U.b r+2*(R*U.b s)+2*(D*U.b r+(2*E+2*(stepCost κ D₁ C u ν*U.b s))) < M*U.b r
  ends : τ ≤ e
  close : 2*(2*κ.C*(G*β+2*(κ₁*(G+2*κ₁))))+(g+D*t)+D*τ ≤ e
  cost : D*U.b r*(2*τ/d)+(2*E+2*(stepCost κ D₁ C u ν*U.b s))+2*(R*U.b s) ≤ e*U.b r
  -- for the first conclusion
  sites : D+1 ≤ D₁
  tube_near : g+D*t ≤ e
  offset : 4*D ≤ s₀
  error : E ≤ e*U.b r

theorem both_on_grid {D₁ C u ε : ℝ} {ν : ℕ}
    (hD₁ : 0 < D₁) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ ν) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    Ev κ fun U s =>
      ∀ (a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ) (K k₀ : ℕ)
        (l : Fin k₀ → Datum) (X Y : AxisZ) (N : Set (ℝ × Tag)) (Z : Fin k₀ → ℕ → AxisZ)
        (c : Fin k₀ → ℕ → ℤ) (b : Fin k₀ → ℕ → Bool),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      Sized U C u ν d D δ e H D₁ R₀ K r s t g s₀ (3*R₂*U.b s) R₁ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M →
      Levels κ C u ν D₁ (g/t+1) A u₁ u₂ H₁ H₂ R₁ R₂ → w ≤ R₀ → Allowed D δ d l →
      (∀ q ∈ N, ∃ i, ∃ n < K, a+n*s+3*s/8 ≤ q.1 ∧ q.1 ≤ a+n*s+5*s/8 ∧
        |(q.2.1:ℝ)-cen U.S r s d t (l i) n| ≤ R₀*U.S.W s) →
      -- the old estimates
      (∀ i, ∀ m j n : ℕ, m+j < K → n < K →
        U.Comparison ε C ν (a+m*s) (((j:ℝ)+1)*s) (cen U.S r s d t (l i) n) u X) →
      -- the single changes
      (∀ i, ∀ n < K, |(c i n:ℝ)-cen U.S r s d t (l i) n| ≤ 1 ∧
        Return U.v (a+n*s+3*s/8) (s/4) (w*U.S.W s) ((if b i n then H₁ else H₂)*U.b s) (c i n)
          (Z i n) ∧
        U.Comparison ε C ν (a+n*s) s (cen U.S r s d t (l i) n)
          (if b i n then u₁ else u₂) (Z i n) ∧
        ∀ x ∈ Icc (a+n*s) (a+n*s+s), ∀ z : Tag, z.1 ∈ tube (U.S.W r) g d t (l i) n →
          (Launch Y x z ↔ Launch (Z i n) x z)) →
      -- the levels
      (∀ i, ∀ j < K, (b i j = true ↔ Reach a s U.v (tube (U.S.W r) g d t (l i))
        (face U.S r d t (l i) 0) j (face U.S r d t (l i) j)
        ⌈U.v*(j*s)-target (4*R₁*U.b s) ((l i).2.2*U.b r) K j⌉ Y)) →
        (∀ i, FollowsLine (U.S.W r) (U.b r) U.v a r d e s₀ (l i) Y) ∧ SingleLine (U.S.W r) (U.b r)
            U.v a r d e s₀ H l N Y := by
  obtain ⟨L₁,ρ,eL,eρ,-,-,ht⟩ := tracked_target (κ := κ) hD₁ hu hC hκ hε cut
  obtain ⟨L₂,ρ₂,eL₂,eρ₂,-,-,hg⟩ := single_on_grid (κ := κ) hD₁ hu hC hκ hε cut
  subst eL eρ eL₂ eρ₂
  filter_upwards [ht,hg,big_ge κ.t₀,ev_ge (show (0:ℝ) ≤ 4 by norm_num),ev_width] with ⟨U,s⟩ ht hg
      hs₀ hs₄ hW₁
  dsimp only at ht hg hs₀ hs₄ hW₁ ⊢
  intro a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w K k₀ l X Y N Z c b
    hX hM hq hz hl hw hA hN hold hnew hlev
  have hs : 0 < s := by linarith
  have hW : 0 < U.S.W s := by linarith
  have hKr : (0:ℝ) < K := Nat.cast_pos.mpr hz.posK
  have hsr : s ≤ r := by
    have h₁ : t ≤ K*t := le_mul_of_one_le_left hz.post.le (by exact_mod_cast hz.posK)
    rw [hz.step]
    exact mul_le_of_le_one_right hz.posr.le (h₁.trans (hz.full.le.trans hz.strip))
  have hWt := width_ratio U hs₀ hsr hz.step
  have hWr : 0 < U.S.W r := U.W_pos r
  have hB : 0 < U.b r := U.b_pos r
  have hg₀ : 0 < g := by
    have h₁ : 0 < g*U.S.W r := lt_of_lt_of_le (mul_pos (by linarith) hW) hz.room'
    exact pos_of_mul_pos_left h₁ hWr.le
  have hsite : ∀ i, ∀ n < K, |(face U.S r d t (l i) n:ℝ)-cen U.S r s d t (l i) n| ≤ D₁*U.S.W s ∧
      |(face U.S r d t (l i) (n+1):ℝ)-cen U.S r s d t (l i) n| ≤ D₁*U.S.W s := by
    intro i n _
    have h₁ := mul_le_mul_of_nonneg_right hz.sites hW.le
    have ht := hz.post
    exact ⟨(slot_site hW₁ hWr.le hWt hz.posd (hA.1 i).2.2.1 hz.posD le_rfl (by linarith)).trans h₁,
      (slot_site hW₁ hWr.le hWt hz.posd (hA.1 i).2.2.1 hz.posD (by push_cast; linarith)
        (by push_cast; linarith)).trans h₁⟩
  have hwin : ∀ (i : Fin k₀) (n : ℕ) (x ρ' : ℝ), ρ' ≤ D₁ → |x-cen U.S r s d t (l i) n| ≤ 1 →
      siteWindow x (ρ'*U.S.W s) ⊆ tube (U.S.W r) g d t (l i) n := by
    intro i n x ρ' hρ' hx
    refine slot_inner (D' := 1) hW (le_trans ?_ hz.room') (by rw [one_mul]; exact hx.trans hW₁)
    exact mul_le_mul_of_nonneg_right (by linarith) hW.le
  have track := fun i => ht a (g/t+1) A u₁ u₂ H₁ H₂ R₁ R₂ (w*U.S.W s) K X Y N (Z i)
    (tube (U.S.W r) g d t (l i)) (cen U.S r s d t (l i)) (face U.S r d t (l i)) (c i) (b i)
    ((l i).2.2*U.b r) hX hM hq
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
      have h₆ := abs_sub_le (j:ℝ) q.2.1 (cen U.S r s d t (l i) n)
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
  · refine best_follows U (cut Y hM.regular) hz.posr hWr hz.posd hz.post hz.posK hz.step
      hz.full (hA.1 i).2.2.1 hz.posD hz.tube_near ?_ ?_ (hk i K le_rfl) (hnear i K le_rfl) hz.save
          hz.error
    · simp [face,Datum.at]
    · simp [face,Datum.at,hz.full,hz.posd.ne']
  · exact hg a r d t g D δ e s₀ H _ R₁ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M R₀ K k₀ l X Y N _ k hX hM hq
      hz.posr hz.posd hz.post hz.posK hz.step hz.full hz.posD hA hz.apart hz.box hz.size hz.room
      hz.room' hN (fun i n j hj => ⟨hold i n j n hj (by omega),hold i n j (n+j) hj hj⟩) hsite hk
          hnear
      hz.save hz.one hz.posG hz.low hz.wide hz.small₁ hz.small hz.outer hz.posβ hz.posδ hz.small₂
      hz.near hz.gap hz.short hz.long hz.away hz.posρ hz.posτ hz.posA hz.posH hz.cheap hz.gains
      hz.ends hz.close hz.cost

open Diameter (Region)
open Insertion

/-- The least target of a line after n panels. -/
def aim (U : Units κ) (r s R : ℝ) (K : ℕ) (l : Datum) (n : ℕ) : ℝ :=
  target (4*R*U.b s) (l.2.2*U.b r) K n

theorem realized {D₁ C u ε : ℝ} {ν : ℕ}
    (hD₁ : 0 < D₁) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ ν) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    Ev κ fun U s => 1 ≤ U.S.W s ∧
      ∀ (a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w : ℝ)
        (K m k₀ : ℕ) [NeZero K] (l : Fin k₀ → Datum) (Q : Region) (read : Reader)
        (k : Request → Rule) (q : Boxes K m → Request) (o : Boxes K m → Origin) (X : Clock)
        (x : Seeds (Boxes K m)) (J : Finset (Boxes K m)),
      Sized U C u ν d D δ e H D₁ R₀ K r s t g s₀ (3*R₂*U.b s) R₁ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M →
      Levels κ C u ν D₁ (g/t+1) A u₁ u₂ H₁ H₂ R₁ R₂ → w ≤ R₀ → Allowed D δ d l →
      (∀ i, ∀ n < K, |(slot U.S r s d t (l i) n:ℝ)| ≤ m) → Fitted U.S a s R₀ q o →
      Change Q (points Q read k q o) (act read k q o) →
      (∀ i y z, Insertion.Inside (q i).band (o i) y z → y ∈ Ioo Q.lo Q.hi ∧ z ∈ Q.sites) →
      Right K (pick U.S r s d t K m) (Test a s U.v (U.S.W r) g d t (face U.S r d t) (aim U r s R₁
          K))
        read k q o X l x J →
      Applies read k q o J X.1 x →
      -- the old estimates
      (∀ i, ∀ m' j n : ℕ, m'+j < K → n < K →
        U.Comparison ε C ν (a+m'*s) (((j:ℝ)+1)*s) (cen U.S r s d t (l i) n) u X.1) →
      -- the single changes
      (∀ i : Boxes K m, let Z := act read k q o X (x,{i})
        Applies read k q o {i} X.1 x ∧
        Return U.v (a+((i.1:ℕ):ℝ)*s+3*s/8) (s/4) (w*U.S.W s)
          ((if i.2.2 then H₁ else H₂)*U.b s) (round (place U.S s i)) Z.1 ∧
        U.Comparison ε C ν (a+((i.1:ℕ):ℝ)*s) s (place U.S s i)
          (if i.2.2 then u₁ else u₂) Z.1) →
        (∀ i, FollowsLine (U.S.W r) (U.b r) U.v a r d e s₀ (l i) (act read k q o X (x,J)).1) ∧
          SingleLine (U.S.W r) (U.b r) U.v a r d e s₀ H l (points Q read k q o X (x,J))
            (act read k q o X (x,J)).1 := by
  filter_upwards [both_on_grid hD₁ hu hC hκ hε cut,ev_width,ev_pos] with ⟨U,s⟩ hb hW hs
  dsimp only at hb hW hs ⊢
  refine ⟨hW,?_⟩
  intro a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w K m k₀ _ l Q read k
    q o X x J hz hl hw hA hm hq hc hQ hJ happ hold hone
  obtain ⟨b,rfl,hb'⟩ := hJ
  have hG : Grid U.S r s d t g D δ R₀ K m l :=
    ⟨hs,hW,U.W_pos r,hz.posd,hz.post,hz.full,hz.apart,
      (mul_le_mul_of_nonneg_right (by linarith [hz.size]) (by linarith)).trans hz.room',hA,hm⟩
  have hP := hG.placed hq
  let b' : Fin k₀ → ℕ → Bool := fun i n => if h : n < K then b i ⟨n,h⟩ else false
  have hb₁ i {n : ℕ} (hn : n < K) : b' i n = b i ⟨n,hn⟩ := dite_eq_left hn
  let p : Fin k₀ → ℕ → Boxes K m := fun i n => pick U.S r s d t K m (l i) n (b' i n)
  have hp i {n : ℕ} (hn : n < K) : p i n ∈ picked (pick U.S r s d t K m) l b :=
    Finset.mem_image.mpr ⟨(i,⟨n,hn⟩),Finset.mem_univ _,by simp [p,hb₁ i hn]⟩
  have hadd := happ.act_adds hQ
  refine hb a d D δ e H R₀ r t g s₀ β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M A u₁ u₂ H₁ H₂ R₁ R₂ w K k₀ l X.1 _ _
    (fun i n => (act read k q o X (x,{p i n})).1) (fun i n => round (place U.S s (p i n))) b'
    X.2 (hc.more hadd) hadd.1 hz hl hw hA ?_ hold ?_ ?_
  · intro y hy
    obtain ⟨j,hj,hin⟩ := points_inside hy
    obtain ⟨⟨i,n⟩,-,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨h₁,h₂⟩ := hG.inside hq n.isLt hin
    exact ⟨i,n,n.isLt,h₁.1.le,by linarith [h₁.2],h₂⟩
  · intro i n hn
    obtain ⟨h₁,h₂⟩ := pick_place hn (hm i n hn) (b' i n)
    obtain ⟨h₃,h₄,h₅⟩ := hone (p i n)
    have h₆ : ((p i n).1:ℕ) = n := h₁
    have h₇ : place U.S s (p i n) = cen U.S r s d t (l i) n := h₂
    rw [h₆] at h₄ h₅
    rw [h₇] at h₅
    refine ⟨?_,h₄,h₅,fun y hy z hzt => ?_⟩
    · rw [h₇,abs_sub_comm]
      exact (abs_sub_round _).trans (by norm_num)
    · refine joint_launch happ (hp i hn) h₃ fun j hj hne hin => ?_
      obtain ⟨⟨i',n'⟩,-,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨h₈,h₉⟩ := hP i' n' n'.isLt _ _ _ hin
      have hnn : (n':ℕ) = n := by
        have g₁ : ((n':ℕ):ℝ) < n+1 := by
          refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
          linarith [h₈.1,hy.2]
        have g₂ : (n:ℝ) < (n':ℕ)+1 := by
          refine lt_of_mul_lt_mul_right (a := s) ?_ hs.le
          linarith [h₈.2,hy.1]
        have g₃ : (n':ℕ) < n+1 := by exact_mod_cast g₁
        have g₄ : n < n'+1 := by exact_mod_cast g₂
        omega
      subst hnn
      have hii : i = i' := by
        by_contra hii
        exact h₉ i hii hzt
      subst hii
      exact hne (by simp [p,b'])
  · intro i j hj
    rw [hb₁ i hj]
    exact hb' i ⟨j,hj⟩

end TetrominoDeposition.Mix.Strip
