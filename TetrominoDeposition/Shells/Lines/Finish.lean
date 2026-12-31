/-
Le Chen. Old connections in the changed clocks, and the way from an added launch to the
end of its panel. It is the hypothesis finish of the panel step. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Older
public import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open Filter Set Function

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)
open GainLinks (Links)
open Variables (Scales Shape atSite markAt atSite_finite stay_allowed traced_stays)
open Interior (CostComparison exitError exit_error_pos)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)}

open scoped Classical in
/-- A path that never leaves its site. -/
theorem still (hx : RegularAxis X) {a b : Layer} (ha : IsLayer none a) (hb : IsLayer none b)
    (hab : a ≤ b) (i : ℤ) (v : ℝ) :
    ∃ p, Endpoints X none a b i i p ∧ (∀ c, p.site c = i) ∧ p.cost v ≤ v*(time b-time a) := by
  let J := (atSite_finite hx a b i).toFinset
  let f := fun t => Decision.mk (after t) (some (i,markAt X i t)) 0
  let p := History.mk a b i (J.sort.map f)
  have h0 : ∀ c, p.site c = i := by
    intro c
    refine traced_stays _ ?_ _ _
    intro d hd
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hd
    rfl
  have hm (t : ℝ) : t ∈ J.sort ↔ t ∈ atSite X a b i := by simp [J]
  have hv : p.Valid X none := by
    refine ⟨ha,hb,hab,?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      have ht : J.sort.Pairwise (· < ·) := J.sortedLT_sort.pairwise
      exact ht.imp (fun {_ _} h => Prod.Lex.lt_iff.mpr (.inl h))
    · intro d hd
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
      obtain ⟨hl,hu,he⟩ := (hm t).mp ht
      refine ⟨stay_allowed _ _ _,hu,before t,hl,?_⟩
      rw [h0]
      exact .inl ⟨t,markAt X i t,Classical.epsilon_spec he,rfl,rfl,rfl⟩
    · intro c d z hc hd hr
      rw [h0] at hr
      rcases hr with ⟨t,e,he,rfl,rfl,rfl⟩|⟨_,h,_⟩|⟨_,h,_⟩
      · have heq : markAt X i t = e :=
          congrArg Prod.snd (Selected.launch_unique hx
            (Classical.epsilon_spec (show ∃ e, Launch X t (i,e) from ⟨_,he⟩)) he)
        exact ⟨f t,List.mem_map.mpr ⟨t,(hm t).mpr ⟨hc,hd,e,he⟩,rfl⟩,rfl,
          congrArg (fun e => some (i,e)) heq⟩
      · cases h
      · cases h
  have hn : 0 ≤ p.reward := (Variables.list_bound (L := p.steps)
    (fun d hd => (hv.2.2.2.2.1 d hd).1) i 0).2.1
  exact ⟨p,⟨⟨hv,rfl,rfl⟩,rfl,h0 _⟩,h0,
    sub_le_self (v * p.duration) (show (0:ℝ) ≤ p.reward by exact_mod_cast hn)⟩

/-- A short stay after a launch and then a connection. -/
theorem stay_link (hY : RegularAxis Y) (cut : Cutting Y) {t δ h v r : ℝ} (hδ : 0 < δ)
    {i j : ℤ} {J : Set ℤ} (hi : i ∈ J) (hl : Links (t+δ) h v r {i} {j} J Y) :
    ∃ p : History, p.Across Y none (after t) (before (t+δ+h)) ∧ p.Confined none J ∧
      p.start = i ∧ p.finish = j ∧ p.cost v ≤ v*δ+r := by
  obtain ⟨q,⟨hq,hj⟩,hq₁,hq₂,hc⟩ := hl i rfl j rfl
  obtain ⟨p,⟨hp,hp₁,hp₂⟩,hs,hd⟩ := still hY (.inr (.inl rfl) : IsLayer none (after t))
    (.inl rfl : IsLayer none (before (t+δ))) (after_le_before (by linarith)) i v
  have he : p.finish = q.start := hp₂.trans hq₁.symm
  obtain ⟨h₁,h₂⟩ := Diameter.splice_two cut hp hq he
  obtain ⟨sl,sr⟩ := Selected.joined_sites cut hp hq he
  refine ⟨p.join q,h₁,fun d hd => ?_,hp₁,h₂.trans hq₂,?_⟩
  · have h₃ : after t ≤ d := h₁.2.1.symm.trans_le hd.2.1
    have h₄ : d ≤ before (t+δ+h) := hd.2.2.trans_eq h₁.2.2
    rcases le_total d (before (t+δ)) with h₅ | h₅
    · rw [sl d ⟨h₃,h₅⟩,hs]
      exact hi
    · rw [sr d ⟨h₅,h₄⟩]
      exact hj d ⟨hd.1,hq.2.1.trans_le h₅,h₄.trans_eq hq.2.2.symm⟩
  · have h₃ : (p.join q).cost v = p.cost v+q.cost v := by
      rw [History.cost,History.cost,History.cost,Diameter.splice_join_reward,Int.cast_add]
      have : p.last = q.first := hp.2.2.trans hq.2.1.symm
      simp only [History.duration,History.join] at this ⊢
      rw [this]
      ring
    have h₄ : time (before (t+δ))-time (after t) = δ := by
      change t+δ-t = δ
      ring
    rw [h₄] at hd
    linarith

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- The cost of an old connection, in units b(s). It depends on the parameter u, so it is
named here: later u grows with the number of panels. -/
def linkCost (S : Scales) (F : Shape) (D C u : ℝ) (k : ℕ) : ℝ :=
  2*F.C*(1+16*D)^F.m+exitError S D C u k

/-- The range of an old connection, in units W_s. -/
def stepRange (S : Scales) (F : Shape) (D C u : ℝ) (k : ℕ) : ℝ :=
  2*F.C*(linkCost S F D C u k+2*(exitError S D C u k+3))

/-- The cost of the pieces of a panel step, in units b(s); w is the velocity. -/
def stepCost (S : Scales) (F : Shape) (D C u w : ℝ) (k : ℕ) : ℝ :=
  |w|+2*linkCost S F D C u k+1

/-- An old connection near its start, over at least an eighth of the panel. -/
theorem old_link (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    ∃ A ρ : ℝ, A = linkCost S F D C u k ∧ ρ = stepRange S F D C u k ∧ 0 < A ∧ 0 < ρ ∧
      ∀ᶠ s : ℝ in atTop, ∀ (a y : ℝ) (X : AxisZ), Cutting X →
      CostComparison S (v 0) F ε C k a s y u X → ∀ t h : ℝ, a ≤ t → t+h ≤ a+s → s/8 ≤ h →
        ∀ i j : ℤ, |(i:ℝ)-y| ≤ D*S.W s → |(j:ℝ)-y| ≤ D*S.W s →
          Links t h (v 0) (A*S.B s) {i} {j} (siteWindow i (ρ*S.W s)) X := by
  have hE : 0 < exitError S D C u k := exit_error_pos hS hD hu hC
  have hF₀ : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  refine ⟨2*F.C*(1+16*D)^F.m+exitError S D C u k,
    2*F.C*(2*F.C*(1+16*D)^F.m+exitError S D C u k+2*(exitError S D C u k+3)),
    rfl,rfl,by positivity,by positivity,?_⟩
  filter_upwards [connect hS hF hD hu hC hk hε,cheap_range hS hF] with s h₁ h₂
  intro a y X cut hc t h ha hb hh i j hi hj _ hi' _ hj'
  obtain rfl := hi'
  obtain rfl := hj'
  have hd : time (before (t+h))-time (before t) = h := by
    change t+h-t = h
    ring
  obtain ⟨p,⟨hp,hp₁,hp₂⟩,hp₃⟩ := h₁ a y X hc (before t) (before (t+h)) (.inl rfl) (.inl rfl)
    ha hb (hh.trans_eq hd.symm) _ _ hi hj
  refine ⟨p,⟨hp,fun c hc' => ?_⟩,hp₁,hp₂,hp₃⟩
  have := h₂ ε C D u a y _ k X p hε hC hk hD hu cut hc hp.1 (by rw [hp.2.1]; exact ha)
    (by rw [hp.2.2]; exact hb) (by rw [hp₁]; exact hi) (by rw [hp₂]; exact hj) hp₃ c hc'
  rw [hp₁] at this
  exact this

end TetrominoDeposition.Shells.Lines
