/-
Le Chen. Proof of SiteChange, the scores: a path split at the slabs, the total after one slab
is changed, the place of every new winner, and the old counted sites far from the change.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReplacementClosure
public import TetrominoDeposition.Cell.SiteReturnTarget
public import TetrominoDeposition.Cell.FixedCountDepth

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.SiteChange

open Graphical SpatialTest IncrementSupply Traced Return Slab

variable {n n' : Counts} {b : Marks} {B B' : Bits}

lemma mem_sites {t s : Time} {y z : ℤ} {h : ℝ} :
    z ∈ FixedCount.sites n b t s y h ↔
      ∃ c : ℤ, passage n b s t z y = (c : WithBot ℤ) ∧ rest n b t y - h ≤ c + rest n b s z := by
  constructor
  · intro hz
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.1 (FixedCount.reachable hz)
    refine ⟨c,hc.symm,?_⟩
    change ((rest n b t y - h : ℝ) : WithBot ℝ) ≤ IncrementSupply.lift (passage n b s t z y) + _ at hz
    rw [← hc] at hz
    exact WithBot.coe_le_coe.1 hz
  · rintro ⟨c,hc,h⟩
    change _ ≤ IncrementSupply.lift (passage n b s t z y) + _
    rw [hc]
    exact WithBot.coe_le_coe.2 h

/-- A best path split at the time r. -/
lemma split (hn : good n) {s r t : Time} (hsr : s ≤ r) (hrt : r ≤ t) {x y q : ℤ}
    (h : passage n b s t x y = (q : WithBot ℤ)) :
    ∃ z a d : ℤ, passage n b s r x z = (a : WithBot ℤ) ∧ passage n b r t z y = (d : WithBot ℤ) ∧
      q = a + d := by
  obtain ⟨z,hz⟩ := (cut_max (b := b) (x := x) (y := y) hn hsr hrt).1
  dsimp only at hz
  rw [h] at hz
  rcases ha : passage n b s r x z with _ | a
  · rw [ha] at hz
    exact absurd ((WithBot.bot_add _).symm.trans hz).symm WithBot.coe_ne_bot
  rcases hd : passage n b r t z y with _ | d
  · rw [hd] at hz
    exact absurd ((WithBot.add_bot _).symm.trans hz).symm WithBot.coe_ne_bot
  rw [ha, hd] at hz
  have e : (((a + d : ℤ)) : WithBot ℤ) = q := hz
  exact ⟨z,a,d,ha,hd,(WithBot.coe_injective e).symm⟩

/-- A best path from z over the k slabs, cut at each slab. -/
lemma cut_slabs (hn : good n) (r : Time) (ℓ : ℕ) (x₀ : ℤ) : ∀ (k : ℕ) (z c : ℤ),
    passage n b (level r ℓ k) r z x₀ = (c : WithBot ℤ) →
    ∃ x q : ℕ → ℤ, x 0 = x₀ ∧ x k = z ∧
      (∀ j < k, passage n b (level r ℓ (j+1)) (level r ℓ j) (x (j+1)) (x j) =
        (q j : WithBot ℤ)) ∧ ∑ j ∈ Finset.range k, q j = c := by
  intro k
  induction k with
  | zero =>
    intro z c h
    rw [show level r ℓ 0 = r by simp [level], passage_instant hn] at h
    split_ifs at h with e
    · refine ⟨fun _ => x₀,fun _ => 0,rfl,e.symm,fun j hj => absurd hj (Nat.not_lt_zero j),?_⟩
      rw [Finset.sum_range_zero]
      exact WithBot.coe_injective h
    · exact absurd h.symm WithBot.coe_ne_bot
  | succ k ih =>
    intro z c h
    obtain ⟨m,a,d,ha,hd,rfl⟩ := split hn (level_anti r ℓ k.le_succ) (level_le r ℓ k) h
    obtain ⟨x,q,h₀,hk,hs,hq⟩ := ih m d hd
    refine ⟨update x (k+1) z,update q k a,?_,update_self _ _ _,fun j hj => ?_,?_⟩
    · rw [update_of_ne (by omega), h₀]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · rw [update_of_ne (by omega), update_of_ne (by omega), update_of_ne (by omega)]
        exact hs j hj'
      · rw [update_self, update_of_ne (by omega), update_self, hk]
        exact ha
    · rw [Finset.sum_range_succ, update_self, Finset.sum_congr rfl fun j hj =>
        update_of_ne (Finset.mem_range.1 hj).ne a q, hq, add_comm]

/-- A counted site gives a continuation from some site at the time r. -/
lemma chain_of_site (hn : good n) {r t : Time} {ℓ k : ℕ} (hrt : r ≤ t) {y i : ℤ} {h : ℝ}
    (hi : i ∈ FixedCount.sites n (marks B) t (level r ℓ k) y h) :
    ∃ (x q : ℕ → ℤ) (d : ℤ), x k = i ∧ Chain n B r ℓ k h (x 0) x q ∧
      passage n (marks B) r t (x 0) y = (d : WithBot ℤ) ∧
      rest n (marks B) t y - h ≤
        d + ∑ j ∈ Finset.range k, (q j : ℝ) + rest n (marks B) (level r ℓ k) (x k) := by
  obtain ⟨c,hc,hle⟩ := mem_sites.1 hi
  obtain ⟨x₀,a,d,ha,hd,rfl⟩ := split hn (level_le r ℓ k) hrt hc
  obtain ⟨x,q,rfl,rfl,hs,rfl⟩ := cut_slabs hn r ℓ x₀ k i a ha
  push_cast at hle
  have g := rest_add hn hrt hd.ge
  refine ⟨x,q,d,rfl,⟨rfl,hs,?_⟩,hd,by linarith⟩
  linarith

/-- The scores at rest agree before the box. -/
lemma rest_same (hn : good n) (hn' : good n') {Z : Set (ℤ × Time)}
    (hZ : ∀ p r g, (p,r) ∉ Z → (fires n (marks B) p r g ↔ fires n' (marks B') p r g)) {τ : Time}
    (hno : ∀ p r, r ≤ τ → (p,r) ∉ Z) (z : ℤ) :
    rest n (marks B) τ z = rest n' (marks B') τ z := by
  refine le_antisymm ?_ ?_
  · obtain ⟨y,p,hp,hle⟩ := flat_start (b := marks B) (i := z) hn (zero_le (a := τ))
    rw [← rest_eq hn] at hle
    exact hle.trans (below_rest hn' (Slab.same_score hn hn' (fun p r g k => (hZ p r g k).1) zero_le
      (fun p r _ h => hno p r h) hp))
  · obtain ⟨y,p,hp,hle⟩ := flat_start (b := marks B') (i := z) hn' (zero_le (a := τ))
    rw [← rest_eq hn'] at hle
    exact hle.trans (below_rest hn (Slab.same_score hn' hn (fun p r g k => (hZ p r g k).2) zero_le
      (fun p r _ h => hno p r h) hp))

/-- A bound on the rise at the time r bounds the rise at t, if the clocks after r
are the same. -/
lemma rise_later (hn : good n) (hn' : good n') {Z : Set (ℤ × Time)}
    (hZ : ∀ p r g, (p,r) ∉ Z → (fires n (marks B) p r g ↔ fires n' (marks B') p r g))
    {r t : Time} (hrt : r ≤ t) (hno : ∀ p u, r < u → (p,u) ∉ Z) {g : ℝ}
    (h : ∀ z, rest n' (marks B') r z ≤ rest n (marks B) r z + g) (y : ℤ) :
    rest n' (marks B') t y ≤ rest n (marks B) t y + g := by
  obtain ⟨y₀,p,hp,hle⟩ := flat_start (b := marks B') (i := y) hn' (zero_le (a := t))
  rw [← rest_eq hn'] at hle
  obtain ⟨z,a,d,ha,hd,rfl⟩ := split hn' zero_le hrt hp
  have g₁ := below_rest hn' ha.ge
  have g₂ := rest_add hn hrt (Slab.same_score hn' hn (fun p r g k => (hZ p r g k).2) hrt
    (fun p u k _ => hno p u k) hd)
  have g₃ := h z
  push_cast at hle
  linarith

/-- One slab of a continuation is changed. Every new best path is near i at the
bottom, and an old counted site far from i stays counted with more allowance. -/
theorem change {C₃ C₅ : ℝ} (hC₅ : 1 ≤ C₅) (hn : good n) (hn' : good n')
    {h β v δ ρ : ℝ} {w ℓ k j : ℕ} (hh : 1 ≤ h) (hb : 0 < β) (hv : 0 ≤ v)
    (hjk : j < k) (hw : (w:ℝ) + 1 ≤ h) (hbℓ : 10^4 * h ≤ β * ℓ) (hbℓ' : β * ℓ ≤ 2 * 10^4 * h)
    (hδ : δ ≤ β/2) {r t : Time} (hkr : ((k*ℓ : ℕ) : Time) ≤ r) (hrt : r ≤ t) {y i : ℤ}
    (hρ : 3 * (C₅ * (k*ℓ+h)) ≤ ρ) (hS : Smooth n B r r i ρ h C₅) {x q : ℕ → ℤ} {d : ℤ}
    (hch : Chain n B r ℓ k h (x 0) x q)
    (hsite : ∀ m ≤ k, |(x m : ℝ) - i| ≤ C₅ * (k*ℓ+h))
    (hd : passage n (marks B) r t (x 0) y = (d : WithBot ℤ))
    (hc : rest n (marks B) t y - h ≤
      d + ∑ j ∈ Finset.range k, (q j : ℝ) + rest n (marks B) (level r ℓ k) (x k))
    (hcon : ConnectedSlab n B v (level r ℓ (j+1)) ℓ (x j) (w+1) (β / (10^5 * (1+v))) C₃)
    (hq : (q j : ℝ) ≤ (v + δ) * ℓ)
    (hf : ∃ f : ClockField, fieldOf n' B' = BoxRedraw.redraw {z | |z - x j| ≤ (w:ℤ)}
      (level r ℓ (j+1)) (level r ℓ (j+1) + ℓ) (fieldOf n B) f)
    (hwin : ∃ q : ℤ, SiteReturn.Reaches n' B' (level r ℓ (j+1)) ℓ (x j) (x (j+1)) w q ∧
      (v + 0.97 * β) * ℓ ≤ q)
    (hno : ¬ Exceeds n' B' v (level r ℓ (j+1)) ℓ (x j) w (3 * β * ℓ)) :
    (∀ z ∈ FixedCount.sites n' (marks B') t (level r ℓ k) y 0,
      |(z:ℝ) - i| ≤ 3 * (C₅ * (k*ℓ+h))) ∧
    ∀ z ∈ FixedCount.sites n (marks B) t (level r ℓ k) y h, 3 * (C₅ * (k*ℓ+h)) < |(z:ℝ) - i| →
      z ∈ FixedCount.sites n' (marks B') t (level r ℓ k) y ((8*10^4+1)*h) := by
  obtain ⟨a,ha⟩ : ∃ a, a = level r ℓ (j+1) := ⟨_,rfl⟩
  obtain ⟨s,hs⟩ : ∃ s, s = level r ℓ k := ⟨_,rfl⟩
  rw [← ha] at hcon hf hwin hno
  rw [← hs] at hc ⊢
  have htop : a + (ℓ:Time) = level r ℓ j := by rw [ha]; exact level_top hkr hjk
  have hatop : a + (ℓ:Time) ≤ r := htop.trans_le (level_le r ℓ j)
  have hsa : s ≤ a := by rw [ha, hs]; exact level_anti r ℓ hjk
  have hst : s ≤ t := (hsa.trans (le_self_add.trans hatop)).trans hrt
  have hC : 0 ≤ C₅ := by linarith
  have hkℓ : (0:ℝ) ≤ k*ℓ := by positivity
  have hhE : h ≤ C₅*(k*ℓ+h) := by
    calc h ≤ k*ℓ+h := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hC₅
  have hxj := hsite j hjk.le
  have hx₀ : |(x j:ℝ) - i| + w + 1 ≤ ρ := by linarith
  have hrs : (r:ℝ) - s ≤ k*ℓ := by
    have g : r ≤ s + ((k*ℓ : ℕ) : Time) := by rw [hs]; exact le_tsub_add
    have g : (r:ℝ) ≤ s + ((k*ℓ : ℕ) : ℝ) := by exact_mod_cast g
    push_cast at g; linarith
  have hZ : ∀ p r g, (p,r) ∉ Box (x j) w a ℓ →
      (fires n (marks B) p r g ↔ fires n' (marks B') p r g) := fun p r g hp => by
    obtain ⟨f,hf⟩ := hf
    exact outside_fires hn.1 hn'.1 le_self_add hf hp g
  have hrsame := rest_same hn hn' hZ (τ := s) (fun p u hu k =>
    absurd k.2.1 (not_lt.2 (hu.trans hsa)))
  -- a path of the old field from the bottom into the box
  have near : ∀ {σ : Time} {z p c : ℤ} {cs : List ℤ}, s ≤ σ → σ ≤ a + ℓ →
      |(p:ℝ) - x j| ≤ w + 1 → Route n (marks B) s p (Ioc s σ) cs z c →
      |(z:ℝ) - i| ≤ 3 * (C₅ * (k*ℓ+h)) := by
    intro σ z p c cs h₁ h₂ hp hcs
    have t₁ := abs_sub_le (p:ℝ) (x j) i
    have g₁ := (hS.2 s σ (by rw [tsub_self]; exact zero_le) h₁ (h₂.trans hatop)).2 z p c cs
      (.inr (by linarith)) hcs
    have g₂ : |(z:ℝ) - p| ≤ cs.length := by exact_mod_cast (cell_size hcs).1
    have g₃ : (σ:ℝ) ≤ r := by exact_mod_cast h₂.trans hatop
    have g₄ : C₅ * ((σ:ℝ) - s + h) ≤ C₅ * (k*ℓ+h) := by gcongr; linarith
    have t₂ := abs_sub_le (z:ℝ) p i
    linarith
  -- the total rises
  have up : rest n (marks B) t y < rest n' (marks B') t y := by
    obtain ⟨q',⟨V,hV,-⟩,hq'⟩ := hwin
    have r₁ := segment_score hn' le_self_add hV
    obtain ⟨c,hc',hcle⟩ := coe_below (chain_above hn hch j hjk.le)
    have r₂ := Slab.same_score hn hn' (fun p r g k => (hZ p r g k).1) (level_le r ℓ j)
      (fun p r h₁ _ h₂ => absurd (h₂.2.2.trans_eq htop) (not_le.2 h₁)) hc'
    rw [← htop] at r₂
    have r₃ := rest_add hn' hatop r₂
    have r₄ := rest_add hn' le_self_add r₁
    have r₅ := rest_same hn hn' hZ (τ := a) (fun p u hu k => absurd k.2.1 (not_lt.2 hu)) (x (j+1))
    have r₆ := rest_add hn' hrt (Slab.same_score hn hn' (fun p r g k => (hZ p r g k).1) hrt
      (fun p r h₁ _ h₂ => absurd (h₂.2.2.trans hatop) (not_le.2 h₁)) hd)
    have r₇ := chain_below hn hch (k-(j+1)) (j+1) (by omega)
    rw [← hs, ← ha] at r₇
    have e : ∑ m ∈ Finset.range k, (q m:ℝ) =
        ∑ m ∈ Finset.range j, (q m:ℝ) + q j + ∑ m ∈ Finset.Ico (j+1) k, (q m:ℝ) := by
      rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ hjk]
    have hc'' : ∑ m ∈ Finset.range j, (q m:ℝ) ≤ c := by exact_mod_cast hcle
    rw [e] at hc
    have a₁ : (v+0.97*β)*ℓ = v*ℓ + 0.97*(β*ℓ) := by ring
    have a₂ : (v+δ)*ℓ ≤ v*ℓ + (β*ℓ)/2 := by
      calc (v+δ)*ℓ ≤ (v+β/2)*ℓ := by gcongr
        _ = _ := by ring
    rw [a₁] at hq'
    linarith
  -- and by at most 4βℓ
  let ε := β/(10^5*(1+v))
  have hε : 0 ≤ ε := by positivity
  have hεv : (1+v)*(ε*ℓ) = β*ℓ/10^5 := by simp only [ε]; field_simp
  have rise : rest n' (marks B') t y ≤ rest n (marks B) t y + 8*10^4*h := by
    refine rise_later hn hn' hZ hrt (fun p u k₁ k₂ => absurd (k₂.2.2.trans hatop) (not_le.2 k₁))
      (fun z => ?_) y
    have g := rise_le (z := z) hn hn' hS hC (by linarith) (by rw [tsub_self]; exact zero_le) hatop
      le_rfl hx₀ hv hε hcon (fun p r g k => (hZ p r g k).2) (g := 3*β*ℓ) (by positivity) hno
    rw [NNReal.coe_natCast, hεv] at g
    linarith
  refine ⟨fun z hz => ?_,fun z hz hfar => ?_⟩
  · obtain ⟨c,hc₁,hc₂⟩ := mem_sites.1 hz
    obtain ⟨cs,hcs⟩ := passage_route hn' hst hc₁
    obtain ⟨S,hS'⟩ := used_of_route hcs
    rcases last_new hn hn' (fun p r g k => (hZ p r g k).2) cs hst hS' with g |
      ⟨σ,p,x₂,Q,C,S₂,g₁,-,⟨m₁,m₂⟩,g₂,-,-,g₃,-⟩
    · have := rest_add hn hst g
      rw [← hrsame z] at hc₂
      linarith
    · obtain ⟨c',hc',-⟩ := coe_below g₃
      obtain ⟨cs',hcs'⟩ := passage_route hn g₁.le hc'
      have m₁' : |(p:ℝ) - x j| ≤ w := by exact_mod_cast m₁
      have g₂' : |(x₂:ℝ) - p| ≤ 1 := by exact_mod_cast g₂
      have t₁ := abs_sub_le (x₂:ℝ) p (x j)
      exact near g₁.le m₂.2 (by linarith) hcs'
  · obtain ⟨c,hc₁,hc₂⟩ := mem_sites.1 hz
    obtain ⟨cs,hcs⟩ := passage_route hn hst hc₁
    obtain ⟨S,hS'⟩ := used_of_route hcs
    rcases first_new hn' hn (fun p r g k => (hZ p r g k).1) cs hst hS' with g |
      ⟨τ,y₁,A,q₁,S₁,cs₁,g₁,-,⟨m₁,m₂⟩,-,-,g₂,-⟩
    · obtain ⟨c',hc',hcc⟩ := coe_below g
      refine mem_sites.2 ⟨c',hc',?_⟩
      have hcc : (c:ℝ) ≤ c' := by exact_mod_cast hcc
      rw [← hrsame z]
      linarith
    · have m₁' : |(y₁:ℝ) - x j| ≤ w := by exact_mod_cast m₁
      exact absurd (near g₁.le m₂.2 (by linarith) (route_of_used g₂)) (not_le.2 hfar)

/-- The count is recovered from the new field. -/
lemma count_change (hn' : good n') {s t : Time} (hst : s ≤ t) {y i : ℤ} {h h' A : ℝ}
    {d : ℕ} (hA : 0 ≤ A) (hd : 2 * A + 1 ≤ d)
    (H : ∀ z ∈ FixedCount.sites n (marks B) t s y h, A < |(z:ℝ) - i| →
      z ∈ FixedCount.sites n' (marks B') t s y h') :
    FixedCount.count n (marks B) t s y h ≤ FixedCount.count n' (marks B') t s y h' + d := by
  let m := ⌊A⌋₊
  have hm : (m:ℝ) ≤ A := Nat.floor_le hA
  have hmd : 2*m+1 ≤ d := by
    have : ((2*m+1 : ℕ):ℝ) ≤ d := by push_cast; linarith
    exact_mod_cast this
  have sub : FixedCount.sites n (marks B) t s y h ⊆
      FixedCount.sites n' (marks B') t s y h' ∪ (Finset.Icc (i-m) (i+m) : Finset ℤ) := by
    intro z hz
    by_cases hf : A < |(z:ℝ) - i|
    · exact .inl (H z hz hf)
    · have : (z - i).natAbs ≤ m := by
        refine Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
        exact not_lt.1 hf
      exact .inr (Finset.mem_coe.2 (Finset.mem_Icc.2 (by omega)))
  have fin := FixedCount.sites_finite hn' hst (marks B') y h'
  refine (ncard_le_ncard sub (fin.union (Finset.finite_toSet _))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [ncard_coe_finset, Int.card_Icc]
  omega

end TetrominoDeposition.Cell.SiteChange
