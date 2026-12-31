/-
Le Chen. The counted time after a slab is changed. Book, Chapter 15. With one whole allowance
m ≤ 4bℓ the counted time s is a contact of the changed field, and no time up to the bottom of
the slab is one.
-/
module

public import TetrominoDeposition.Cell.ContactOnce
public import TetrominoDeposition.Cell.SlabGainClosure

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.ContactChange

open Graphical IncrementSupply Competition Traced Return DisjCert ContactRaise

variable {n n' : Counts} {B B' : Bits} {s s₁ t : Time} {y a : ℤ} {h : ℝ}

/-- A total is at most the best score. -/
lemma total_best (hn : good n) (hst : s ≤ t) (i : ℤ) :
    total n (marks B) t s y a i ≤ ((best n (marks B) t y a : ℝ) : WithBot ℝ) := by
  have h₀ : left n (marks B) t s i + ((rest n (marks B) s i : ℝ) : WithBot ℝ) ≤
      ((rest n (marks B) t 0 : ℝ) : WithBot ℝ) := PairedEnd.own_best hn hst (marks B) 0 i
  have h₁ : right n (marks B) t s y i + ((rest n (marks B) s i : ℝ) : WithBot ℝ) ≤
      ((rest n (marks B) t y : ℝ) : WithBot ℝ) := PairedEnd.own_best hn hst (marks B) y i
  have b₀ : rest n (marks B) t 0 ≤ best n (marks B) t y a := le_max_left _ _
  have b₁ : a + rest n (marks B) t y ≤ best n (marks B) t y a := le_max_right _ _
  rw [total, joint, max_add]
  refine max_le (h₀.trans (WithBot.coe_le_coe.2 b₀)) ?_
  rw [add_right_comm]
  refine (add_le_add_left h₁ _).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith

lemma contact_best (hn : good n) (hst : s ≤ t) {D : ℝ}
    (hc : Contact n (marks B) t s y a (best n (marks B) t y a - D)) :
    D ≤ best n (marks B) t y a := by
  unfold Contact at hc
  rw [sub_sub_cancel] at hc
  exact WithBot.coe_le_coe.1 (hc.1.trans (total_best hn hst _))

lemma contact_mono {b : Marks} {h' : ℝ} (hh : h ≤ h') (hc : Contact n b t s y a h) :
    Contact n b t s y a h' := by
  have g : ((best n b t y a - h' : ℝ) : WithBot ℝ) ≤ ((best n b t y a - h : ℝ) : WithBot ℝ) :=
    WithBot.coe_le_coe.2 (by linarith)
  exact ⟨g.trans hc.1,g.trans hc.2⟩

/-- A rise of all scores at s₁ by at most G raises the later ones by at most G. -/
lemma rest_rise (hn : good n) (hn' : good n') (h₁ : s₁ ≤ t)
    (hA : SameAfter s₁ (fieldOf n B) (fieldOf n' B')) {G : ℝ}
    (hG : ∀ z, rest n' (marks B') s₁ z ≤ rest n (marks B) s₁ z + G) (o : ℤ) :
    rest n' (marks B') t o ≤ rest n (marks B) t o + G := by
  obtain ⟨y₀,q,hq,hle⟩ := flat_start (b := marks B') (i := o) hn' (zero_le (a := t))
  rw [← Slab.rest_eq hn'] at hle
  obtain ⟨cs,hcs⟩ := passage_route hn' zero_le hq
  obtain ⟨S,hS⟩ := Slab.used_of_route hcs
  obtain ⟨z,q₁,q₂,cs₁,cs₂,S₂,-,r₁,u₂,rfl⟩ := ContactOnce.used_split (zero_le (a := s₁)) hS
    Ioc_subset_Ioi_self (Ioc_subset_Ioc_right h₁)
  have ew : Ioc 0 t ∩ Ioi s₁ = Ioc s₁ t := by
    ext r
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨zero_le.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [ew] at r₁
  have up : rest n (marks B) s₁ z + q₁ ≤ rest n (marks B) t o := by
    refine Slab.rest_add hn h₁ ?_
    rw [← passage_same hn.1 hn'.1 hA]
    exact best_weight hn' h₁ ⟨cs₁,r₁⟩
  have dn := Slab.below_rest hn' (best_weight hn' zero_le ⟨cs₂,Slab.route_of_used u₂⟩)
  have := hG z
  push_cast at hle
  linarith

lemma best_rise (hn : good n) (hn' : good n') (h₁ : s₁ ≤ t)
    (hA : SameAfter s₁ (fieldOf n B) (fieldOf n' B')) {G : ℝ}
    (hG : ∀ z, rest n' (marks B') s₁ z ≤ rest n (marks B) s₁ z + G) :
    best n' (marks B') t y a ≤ best n (marks B) t y a + G := by
  have b₀ : rest n (marks B) t 0 ≤ best n (marks B) t y a := le_max_left _ _
  have b₁ : a + rest n (marks B) t y ≤ best n (marks B) t y a := le_max_right _ _
  refine max_le ?_ ?_
  · have := rest_rise hn hn' h₁ hA hG 0
    change rest n' (marks B') t 0 ≤ _
    linarith
  · have := rest_rise hn hn' h₁ hA hG y
    change a + rest n' (marks B') t y ≤ _
    linarith

open Slab in
/-- One slab of a nearly best continuation from the cut is changed as in
slab_change. Then for some whole m ≤ 4bℓ the time s is a contact of the changed
field with allowance m, and no time up to the bottom of the slab is. -/
theorem contact_change {C₃ C₅ : ℝ} (hC₅ : 1 ≤ C₅) :
    ∀ L C₄ : ℝ, 10^4*(9*C₅+3) ≤ L → 6*C₅ ≤ C₄ →
    ∀ (n n' : Counts) (B B' : Bits), good n → good n' →
    ∀ (h b v : ℝ) (w ℓ k j : ℕ), 1 ≤ h → 0 < b → b ≤ 1/2 → 0 ≤ v → 1 ≤ ℓ → j < k →
      (w:ℝ) + 1 ≤ h → L * h ≤ b * ℓ → b * ℓ ≤ 2 * L * h →
    let R : Time := ((k * ℓ : ℕ) : Time) + (3 * h + 5).toNNReal
    ∀ s s₁ t : Time, R ≤ s → s₁ ≤ s - h.toNNReal → (s:ℝ) ≤ s₁ + (3 * h + 5) → s ≤ t →
    ∀ (y a : ℤ), 1 ≤ y → Contact n (marks B) t s y a h →
      let i := cut n (marks B) t s y a
      fieldOf n B ∉ ContactWait.silentAt s h.toNNReal i →
    ∀ (x q : ℕ → ℤ) (W : Set ClockField),
      let e := level s₁ ℓ (j+1)
      Smooth n B s R i (C₄ * R) h C₅ → Chain n B s₁ ℓ k h i x q →
      |(x j : ℝ) - i| ≤ C₅ * (k * ℓ + h) →
      ConnectedSlab n B v e ℓ (x j) (w+1) (b / (10^5 * (1+v))) C₃ →
      |(x (j+1) : ℝ) - x j| ≤ b / 10^5 * ℓ → (q j : ℝ) ≤ (v + b / 10^5) * ℓ →
      Quiet n e → Quiet n' e → (∃ f : ClockField, fieldOf n' B' =
        BoxRedraw.redraw {z | |z - x j| ≤ (w:ℤ)} e (e + ℓ) (fieldOf n B) f) →
      Wins W v e ℓ (x j) w b → fieldOf n' B' ∈ W →
        ∃ m : ℕ, (m:ℝ) ≤ 4 * b * ℓ ∧ Contact n' (marks B') t s y a m ∧
          ∀ s' ≤ e, ¬ Contact n' (marks B') t s' y a m := by
  intro L C₄ hL hC₄ n n' B B' hn hn' h b v w ℓ k j hh hb hb1 hv hℓ hjk hw hLb hLb' R s s₁ t hRs hsw
    hs hst y a hy hc i hx x q W e hS hch hxj hcon hxx hq hqa hqa' hchg hwin hW
  have hs₁ : s₁ ≤ s := hsw.trans tsub_le_self
  obtain ⟨g₁,g₂⟩ := slab_change hC₅ L C₄ (by linarith) hC₄ n n' B B'
    hn hn' h b v w ℓ k j hh hb hb1 hv hℓ hjk hw hLb hLb' s s₁ hRs hs₁ hs i x q W hS hch hcon hxx hq
    hqa hqa' hchg hwin hW
  -- the slab lies in the region
  have hRr : (R:ℝ) = k*ℓ + (3*h+5) := by
    simp only [R, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
  have hks : ((k*ℓ : ℕ) : Time) ≤ s₁ := by
    rw [← NNReal.coe_le_coe] at hRs ⊢
    rw [hRr] at hRs
    push_cast
    linarith
  have hsR : s - R ≤ level s₁ ℓ k := by
    rw [tsub_le_iff_right]
    have e₁ : level s₁ ℓ k + ((k*ℓ : ℕ) : Time) = s₁ := tsub_add_cancel_of_le hks
    have : level s₁ ℓ k + R = s₁ + (3*h+5).toNNReal := by
      simp only [R]; rw [← add_assoc, e₁]
    rw [this, ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
    exact hs
  have htop : e + (ℓ:Time) = level s₁ ℓ j := by
    simp only [e]
    rw [← level_succ]
    refine tsub_add_cancel_of_le (le_tsub_of_add_le_left (le_trans ?_ hks))
    rw [← Nat.cast_add]
    exact_mod_cast (show j*ℓ + ℓ ≤ k*ℓ by nlinarith)
  have hRe : s - R ≤ e := hsR.trans (level_anti s₁ ℓ hjk)
  have hes : e + (ℓ:Time) ≤ s₁ := htop.trans_le (level_le s₁ ℓ j)
  have hRs₁ : s - R ≤ s₁ := hRe.trans (level_le s₁ ℓ (j+1))
  have hC : 0 ≤ C₅ := by linarith
  have hD' : 6*C₅*R ≤ C₄*R := by
    gcongr
  have hkℓ : (0:ℝ) ≤ k*ℓ := by positivity
  have hRC : (R:ℝ) ≤ C₅*R := le_mul_of_one_le_left R.coe_nonneg hC₅
  have hhR : 3*h + 5 ≤ R := by rw [hRr]; linarith
  have hx₀ : |(x j:ℝ) - i| + w + 1 ≤ C₄*R := by
    have : C₅*(k*ℓ+h) ≤ C₅*R := by gcongr; rw [hRr]; linarith
    linarith
  have hρ : 1 ≤ C₄*R := by linarith
  have hbℓ : 0 ≤ b*ℓ := by positivity
  have hsmall : 10^4*((9*C₅+3)*h) ≤ b*ℓ := by
    have : 10^4*(9*C₅+3)*h ≤ L*h := by
      gcongr
    linarith
  have hCh : 0 ≤ C₅*h := by positivity
  -- the loss from s down to s₁
  have k0 : |(i:ℝ) - i| ≤ C₄*R := by rw [sub_self, abs_zero]; linarith
  have k1 : |((i+1 : ℤ):ℝ) - i| ≤ C₄*R := by simpa using hρ
  have ht := ((hS.2 s₁ s hRs₁ hs₁ le_rfl).1 i k0).2
  have hx1 := hS.1 s tsub_le_self le_rfl (i+1) i k1 k0
  rw [show |((i+1 : ℤ):ℝ) - i| = 1 by simp] at hx1
  have hE : C₅*((s:ℝ) - s₁ + h) ≤ 9*(C₅*h) := by
    have : (s:ℝ) - s₁ + h ≤ 9*h := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hC]
  have hA : SameAfter s₁ (fieldOf n B) (fieldOf n' B') := by
    obtain ⟨f,hf⟩ := hchg
    rw [hf]
    exact (redraw_after le_self_add (stream_mono hn.1 B) f).later hes
  have again := ContactAgain.contact_again (E := 9*(C₅*h) + 2*h) (G := 0.999*b*ℓ) hn hn' hsw hA hc hx
    (by change rest n (marks B) s i ≤ rest n (marks B) s₁ i + _; linarith)
    (by change rest n (marks B) s (i+1) ≤ rest n (marks B) s₁ i + _
        linarith [(abs_le.mp hx1).2])
    g₁
  have low := contact_best hn' hst again
  have up : best n' (marks B') t y a ≤ best n (marks B) t y a + 4*b*ℓ :=
    best_rise hn hn' (hs₁.trans hst) hA fun z => (g₂ z).1
  -- the whole allowance
  let X := best n' (marks B') t y a - best n (marks B) t y a - 0.998*(b*ℓ)
  have hX : 0 ≤ X := by simp only [X]; linarith
  have m₁ := Nat.le_ceil X
  have m₂ := Nat.ceil_lt_add_one hX
  have hbig : 1 ≤ 0.001*(b*ℓ) := by linarith
  refine ⟨⌈X⌉₊,by simp only [X] at m₂ ⊢; linarith,contact_mono ?_ again,fun s' hs' hc' => ?_⟩
  · refine le_trans ?_ m₁
    simp only [X]
    linarith
  · have hε : (1+v)*(b/(10^5*(1+v))*((ℓ:Time):ℝ)) = b*ℓ/10^5 := by
      rw [NNReal.coe_natCast]; field_simp
    obtain ⟨-,-,hno⟩ := hwin n' B' hn' hqa' hW
    refine ContactOnce.no_later (D := best n' (marks B') t y a - ⌈X⌉₊) (g := 0.995*b*((ℓ:Time):ℝ))
      hn hn' hS hC (by linarith) hRe hes hs₁ hst hx₀ hv (by positivity) hcon
      (fun p r g hp => (outside_fires hn.1 hn'.1 le_self_add hchg.choose_spec hp g).2) hA hs'
      (by positivity) hno hy ?_ (by rwa [sub_sub_cancel])
    rw [hε, NNReal.coe_natCast]
    simp only [X] at m₂ ⊢
    linarith

end TetrominoDeposition.Cell.ContactChange
