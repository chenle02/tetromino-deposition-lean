/-
Le Chen. The second conclusion for all paths, from the tracked least costs of the lines,
the places of the added launches in the boxes of the grid, and the old cost estimates. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Grouped
public import TetrominoDeposition.Shells.Lines.Grid
public import TetrominoDeposition.Shells.Lines.Between
public import TetrominoDeposition.Shells.Lines.Outside
public import TetrominoDeposition.Shells.Lines.Used

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- The centre of the box of the line l on the panel n. -/
def cen (S : Scales) (r s d t : ℝ) (l : Datum) (n : ℕ) : ℝ := S.W s*slot S r s d t l n

/-- R₀ is the size of the boxes, D₁ the size for which the old estimates are used. -/
theorem single_on_grid (hS : S.Physical v) (hF : F.Valid S v B₀) {D₁ C u ε : ℝ} {κ : ℕ}
    (hD₁ : 0 < D₁) (hu : 1 ≤ u) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hε : ε ∈ Ioo (0:ℝ) (1/4))
    (cut : ∀ X, RegularAxis X → Cutting X) :
    ∃ L ρ : ℝ, L = stepCost S F D₁ C u (v 0) κ ∧ ρ = stepRange S F D₁ C u κ ∧ 0 < L ∧ 0 < ρ ∧
      ∀ᶠ s : ℝ in atTop,
      ∀ (a r d t g D δ e s₀ H E R β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M R₀ : ℝ) (K k₀ : ℕ)
        (l : Fin k₀ → Datum) (X Y : AxisZ) (N : Set (ℝ × Tag)) (y k : Fin k₀ → ℕ → ℤ),
      RegularAxis X → More X Y N → (∀ q ∈ N, ∀ t, ¬ Launch X q.1 t) →
      -- the grid
      0 < r → 0 < d → 0 < t → 0 < K → s = r*t → K*t = d → 0 ≤ D → Allowed D δ d l → 2*g < δ →
      0 ≤ R₀ → R₀+1 ≤ D₁ → (D₁+ρ+1)*S.W s ≤ g*S.W r → (D₁+1+1)*S.W s ≤ g*S.W r →
      -- the added launches are in the boxes
      (∀ q ∈ N, ∃ i, ∃ n < K, a+n*s+3*s/8 ≤ q.1 ∧ q.1 ≤ a+n*s+5*s/8 ∧
        |(q.2.1:ℝ)-cen S r s d t (l i) n| ≤ R₀*S.W s) →
      -- the old estimates
      (∀ i, ∀ n j : ℕ, n+j < K →
        CostComparison S (v 0) F ε C κ (a+n*s) (((j:ℝ)+1)*s) (cen S r s d t (l i) n) u X ∧
        CostComparison S (v 0) F ε C κ (a+n*s) (((j:ℝ)+1)*s) (cen S r s d t (l i) (n+j)) u X) →
      -- the tracked least costs
      (∀ i, ∀ n < K, |(y i n:ℝ)-cen S r s d t (l i) n| ≤ D₁*S.W s ∧
        |(y i (n+1):ℝ)-cen S r s d t (l i) n| ≤ D₁*S.W s) →
      (∀ i, ∀ j ≤ K, Best a s (v 0) (tube (S.W r) g d t (l i)) (y i 0) j (y i j) (k i j) Y) →
      (∀ i, ∀ j ≤ K,
        |v 0*(j*s)-k i j-target (4*R*S.B s) ((l i).2.2*S.B r) K j| ≤ E) →
      -- the constants of the outside parts
      4*R*S.B s*K = s₀*S.B r → 1 ≤ R → 0 ≤ G → exitError S D₁ C u κ+3 ≤ R →
      (∀ j : ℕ, exitError S (wider S F D₁ C u (G*S.B r/S.B (((j:ℝ)+1)*s)) κ) C u κ+3 ≤ R) →
      R*S.B s ≤ κ₁*S.B r → R*S.B s ≤ S.B r →
      (∀ j : ℕ, 3*R*S.B s*j ≤ (G+1)*S.B r →
        ((j:ℝ)+1)*s ≤ τ*r ∧ S.B (((j:ℝ)+1)*s) ≤ β*S.B r) →
      -- the constants of the parts between
      0 < β₂ → 0 ≤ δ₁ → 7*R*S.B s ≤ κ₂*S.B r → (R₀+1)*S.W s ≤ ρ₁*S.W r →
      δ₁*S.W r+1 ≤ (g-2*D*t-ρ₁-D*(θ*d+t))*S.W r →
      (∀ j : ℕ, (j:ℝ) < θ*K → S.B (((j:ℝ)+1)*s) ≤ β₂*S.B r) →
      (M+κ₂)*S.B r ≤ 3*R*(θ*K)*S.B s → M+κ₂ ≤ δ₁/(2*F.C*β₂) →
      -- the constants of the conclusion
      let ρ₂ := 2*(2*F.C*(G*β+2*(κ₁*(G+2*κ₁))))
      let A := 2*E+2*(L*S.B s)
      0 ≤ ρ₂ → 0 ≤ τ → 0 ≤ A → 0 ≤ H → H*S.B r+R*S.B s+(D*S.B r+A) ≤ G*S.B r →
      H*S.B r+2*(R*S.B s)+2*(D*S.B r+A) < M*S.B r → τ ≤ e → ρ₂+(g+D*t)+D*τ ≤ e →
      D*S.B r*(2*τ/d)+A+2*(R*S.B s) ≤ e*S.B r →
        Single S (v 0) a r d e s₀ H l N Y := by
  obtain ⟨L,ρ,eL,eρ,hL,hρ,hg⟩ := grouped hS hF hD₁ hu hC hκ hε cut
  have hWe : ∀ᶠ s : ℝ in atTop, 1 ≤ S.W s := by
    filter_upwards [Selected.Rally.grows hS] with s hs
    have : S.W s = S.B s*S.B s := by simp [Scales.W,Variables.width,sq]
    rw [this]
    exact one_le_mul_of_one_le_of_one_le hs hs
  refine ⟨L,ρ,eL,eρ,hL,hρ,?_⟩
  filter_upwards [hg,between_dear hS hF,outside hS hF,hWe,eventually_ge_atTop S.t₀,
    eventually_ge_atTop (4:ℝ)] with s hg hb ho hW hs₀ hs₄
  intro a r d t g D δ e s₀ H E R β κ₁ G τ β₂ κ₂ θ δ₁ ρ₁ M R₀ K k₀ l X Y N y k hX hM hq hr hd ht hK
    hst hKt hD hl hgδ hR₀ hR₁ hin hap hN hO hy best track hσ hR hG hR₂ hwide hκ₁ hRB hfit hβ₂ hδ₁
    hκ₂ hρ₁ hfar hsc long short ρ₂ A hρ₂ hτ hA hH hGe hMs hτe hee hcost p hp hf₀ hf₁ hused hpc
  have hs := hS.t₀_pos.trans_le hs₀
  have hWs : 0 < S.W s := zero_lt_one.trans_le hW
  have hWr := hS.W_pos hr
  have hBr := hS.pos r hr
  have hBs := hS.pos s hs
  have cX := cut X hX
  have cY := cut Y hM.regular
  have hend : (K:ℝ)*s = d*r := by rw [hst,← hKt]; ring
  have hpan {n : ℕ} (hn : n < K) : (n:ℝ)*t ∈ Icc 0 d := by
    refine ⟨by positivity,?_⟩
    rw [← hKt]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) ht.le
  -- a site of a tube next to a launch of a box is in the tube of the same line
  have same {i j : Fin k₀} {n : ℕ} (hn : n < K) {x z : ℤ} (hx : x ∈ tube (S.W r) g d t (l i) n)
      (hxz : |(x:ℝ)-z| ≤ 1) (hz : |(z:ℝ)-cen S r s d t (l j) n| ≤ R₀*S.W s) : i = j :=
    slot_apart hW hWr hgδ hd hl (hpan hn) hap hx hxz
      (hz.trans (mul_le_mul_of_nonneg_right (by linarith) hWs.le))
  have near {z : ℝ} {x : ℤ} {c : ℝ} (hxz : |(x:ℝ)-z| ≤ 1) (hz : |z-c| ≤ R₀*S.W s) :
      |(x:ℝ)-c| ≤ D₁*S.W s := by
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
      |(p.site (before (q j).1):ℝ)-cen S r s d t (l (i₀ (q j))) (m j)| ≤ D₁*S.W s :=
    near ((h.hit j hj).site_near cY hp (.inl rfl) le_rfl (hlayer j)) (hbox _ (mem j hj))
  have a₁ (j : ℕ) (hj : j ≤ n) :
      |(p.site (after (q j).1):ℝ)-cen S r s d t (l (i₀ (q j))) (m j)| ≤ D₁*S.W s :=
    near ((h.hit j hj).site_near cY hp (.inr (.inl rfl)) (hlayer j) le_rfl) (hbox _ (mem j hj))
  have hmK := (hm n le_rfl).1
  have hcast : ((K-m n-1:ℕ):ℝ) = (K:ℝ)-m n-1 := by
    rw [Nat.sub_sub,Nat.cast_sub hmK]; push_cast; ring
  have hO₀ := (hO (i₀ (q 0)) 0 (m 0) (by rw [zero_add]; exact (hm 0 n.zero_le).1)).2
  rw [zero_add,Nat.cast_zero,zero_mul,add_zero] at hO₀
  have hO₁ := (hO (i₀ (q n)) (m n) (K-m n-1) (by omega)).1
  obtain ⟨⟨low₀,low₁⟩,out₀,out₁⟩ := ho ε C D₁ u a _ _ r d R β κ₁ G τ κ K n X Y N p q m hε hC hκ
    hD₁ hu cX cY hM h hp hf₀ hf₁ hend hm hO₀ hO₁ (a₀ 0 n.zero_le) (a₁ n le_rfl) hBr hR hG hR₂
    hwide hκ₁ hRB hfit
  refine h.single cY hp hr hWr hBr hd ht hK hst hKt hD hl hσ hf₀ hf₁ hm (A := A) (O := R*S.B s)
    (M := M*S.B r) (ρ := ρ₂) (τ := τ) hρ₂ hτ ?_ ?_ ?_ ?_ low₀ low₁
    (fun hc => out₀ (hc.trans hGe)) (fun hc => out₁ (hc.trans hGe)) hMs hτe hee hcost hpc
  · have h₁ : 0 ≤ H*S.B r := mul_nonneg hH hBr.le
    have h₂ : 0 ≤ D*S.B r := mul_nonneg hD hBr.le
    have h₃ : 0 ≤ R*S.B s := by positivity
    linarith
  · -- a group in one tube
    intro i j hij hj z hz
    refine hg a E (4*R*S.B s) ((l z).2.2*S.B r) K X Y N (tube (S.W r) g d t (l z))
      (cen S r s d t (l z)) (y z) (k z) hX hM hq (fun n' hn' => ?_) (fun n' _ x hx =>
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
    have h₁ := slot_inner (S := S) (r := r) (s := s) (d := d) (t := t) (l := l (i₀ (q j)))
      (m := m j) (g := g) (D' := D₁) (ρ := 1) hWs hap (x := ((q j).2.1:ℝ))
      ((hbox _ (mem j hj)).trans (mul_le_mul_of_nonneg_right (by linarith) hWs.le))
    refine fun x hx => h₁ ?_
    have h₂ : |(x:ℝ)-(q j).2.1| ≤ 1 := hx
    change |(x:ℝ)-(q j).2.1| ≤ 1*S.W s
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
    refine hb ε C D₁ D u a _ _ r d t g ρ₁ R δ₁ β₂ θ κ₂ M κ K n j X Y N p q m (l z) hε hC hκ hD₁ hu cX
      cY hM h hp hr hd ht hst hKt (hl.1 z).2.2.1 hD hm hj b₁ b₂ (a₁ j hj.le)
      (e₂ ▸ a₀ (j+1) hj) ?_ hR₂ hβ₂ hδ₁ hκ₂ hfar hsc long short hleave
    have h₁ := hbox _ hmem
    rw [← e₂,← site₀ (j+1) hj] at h₁
    have h₂ := slot_near (S := S) (r := r) (d := d) (t := t) (l := l z) (m := m (j+1)) hWs
    rw [abs_sub_comm] at h₂
    have h₃ := abs_sub_le (p.site (before (q (j+1)).1):ℝ) (cen S r s d t (l z) (m (j+1)))
      (S.W r*(l z).at d (m (j+1)*t))
    unfold cen at h₁ h₃
    linarith

end TetrominoDeposition.Shells.Lines
