/-
Le Chen. The entries of the original arrays on the windows are present, and each best
path to or from a window site completes along the witness to a path of small slack. Book,
Chapter 16: "Move the ends of its two pieces there to b' by continuity on [-1/2,-h] and
[-h,1/2]. This also proves finiteness."
-/
module

public import TetrominoDeposition.Exchange.MatchShift
public import TetrominoDeposition.Exchange.MatchOuter
public import TetrominoDeposition.Shells.Variables.Passive

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables CuttingPlanarity

variable {s : System} {J : Bool} {π : History} {c' v : ℝ} {i : ℤ}

/-- The cost of a path with its end layers known. -/
lemma cost_at {p : History} {a b : ℝ} (h1 : p.first = before a) (h2 : p.last = before b) (v : ℝ) :
    p.cost v = v*(b-a) - p.reward := by
  rw [History.cost,History.duration,h1,h2]
  rfl

/-- The witness π moved at the time m to the site i, on [b₀,m] and on [m,b₁]. -/
lemma moved (hπ : s.Runs none J π c') {ρ W B K L δ η b₀ m b₁ : ℝ}
    (hC : Connections s.axis none v ρ W B 8 K (1/16) L δ η) (hδ : 0 ≤ δ*ρ) (hw : 0 ≤ δ*W)
    (h0 : -s.cut.1 ≤ b₀) (h0m : b₀ + 1/16*ρ ≤ m) (hm1 : m + 1/16*ρ ≤ b₁) (h1 : b₁ ≤ s.rest)
    (hρ : 0 ≤ ρ) (n0 : |b₀| ≤ 8*ρ) (nm : |m| ≤ 8*ρ) (n1 : |b₁| ≤ 8*ρ)
    (s0 : |(π.site (before b₀):ℝ)| ≤ K*W) (sm : |(π.site (before m):ℝ)| ≤ K*W)
    (s1 : |(π.site (before b₁):ℝ)| ≤ K*W) (hi : |(i:ℝ)| ≤ K*W)
    (hd : |(π.site (before m):ℝ) - i| ≤ δ*W) :
    ∃ u w, Endpoints s.axis none (before (-s.cut.1)) (before m) π.start i u ∧
      (∃ y, Endpoints s.axis none (before m) (before s.rest) i y w) ∧
      u.cost v ≤ (π.restrict π.first (before m)).cost v + η*B ∧
      w.cost v ≤ (π.restrict (before m) π.last).cost v + η*B := by
  have hc := cutting s.axis
  obtain ⟨⟨hv,f,l⟩,-⟩ := hπ
  have on {x : ℝ} (g1 : -s.cut.1 ≤ x) (g2 : x ≤ s.rest) : π.On none (before x) :=
    ⟨before_layer _ _,by rw [f]; exact Windows.before_iff.mpr g1,by
      rw [l]; exact Windows.before_iff.mpr g2⟩
  have o0 := on h0 (by linarith)
  have om := on (x := m) (by linarith) (by linarith)
  have o1 := on (x := b₁) (by linarith) h1
  have l0 := Windows.before_iff.mpr (show b₀ ≤ m by linarith)
  have l1 := Windows.before_iff.mpr (show m ≤ b₁ by linarith)
  have g0 : 1/16*ρ ≤ time (before m) - time (before b₀) := by
    change _ ≤ m - b₀
    linarith
  have g1 : 1/16*ρ ≤ time (before b₁) - time (before m) := by
    change _ ≤ b₁ - m
    linarith
  obtain ⟨r,hr,cr⟩ := connect_near hC
    ⟨before_layer _ _,before_layer _ _,n0,nm,g0,s0,sm⟩
    ⟨before_layer _ _,before_layer _ _,n0,nm,g0,s0,hi⟩ (by simpa using hδ) (by simpa using hδ)
    (by simpa using hw) hd (cut_endpoints hc hv o0 om l0)
  obtain ⟨t,ht,ct⟩ := connect_near hC
    ⟨before_layer _ _,before_layer _ _,nm,n1,g1,sm,s1⟩
    ⟨before_layer _ _,before_layer _ _,nm,n1,g1,hi,s1⟩ (by simpa using hδ) (by simpa using hδ)
    hd (by simpa using hw) (cut_endpoints hc hv om o1 l1)
  obtain ⟨gu,cu⟩ := glue hc (cut_endpoints hc hv (on_first hv) o0 o0.2.1) hr v
  obtain ⟨gw,cw⟩ := glue hc ht (cut_endpoints hc hv o1 (on_last hv) o1.2.2) v
  rw [site_initial hv,f] at gu
  rw [l] at gw
  refine ⟨_,_,gu,⟨_,gw⟩,?_,?_⟩
  · rw [← f,cu,cut_cost hc hv (on_first hv) o0 om o0.2.1 l0 v]
    linarith
  · rw [← l,cw,cut_cost hc hv om o1 (on_last hv) l1 o1.2.2 v]
    linarith

/-- The entries at i are present on both windows, and best paths complete to paths of slack
at most (x+2η)B in the class of the witness. Here u is the relative time of the windows. -/
theorem entry_fill (hs : s.Admissible) (hπ : s.Runs none J π c') {x η B m : ℝ}
    (hx : s.best J - x*B ≤ c' + π.reward) (h0 : -s.cut.1 ≤ -m) (hm : 0 ≤ m)
    (h : ∃ u w, Endpoints s.axis none (before (-s.cut.1)) (before (-m)) π.start i u ∧
      (∃ y, Endpoints s.axis none (before (-m)) (before s.rest) i y w) ∧
      u.cost v ≤ (π.restrict π.first (before (-m))).cost v + η*B ∧
      w.cost v ≤ (π.restrict (before (-m)) π.last).cost v + η*B) :
    s.arrival m J i ≠ ⊥ ∧ ∀ c p, BestEntry s m J i c p → ∃ P, s.Runs none J P c ∧
      s.best J - (x+2*η)*B ≤ c + P.reward ∧
      ∀ d ∈ Icc p.first (before (-m)), P.site d = p.site d := by
  have hc := cutting s.axis
  have hr : 0 < s.rest := sub_pos.mpr hs.time.2
  obtain ⟨u,w,hu,⟨y,hw⟩,cu,cw⟩ := h
  have ho : Windows.Offered s J π.start c' := by cases J <;> exact hπ.2
  have h1 := Windows.le_arrival hs hm (by linarith) ho hu
  refine ⟨fun e => absurd (le_bot_iff.mp (e ▸ h1)) WithBot.coe_ne_bot,fun c p ⟨op,hp,ep⟩ => ?_⟩
  rw [ep] at h1
  have h2 : c' + (u.reward:ℝ) ≤ c + p.reward := WithBot.coe_le_coe.mp h1
  obtain ⟨gP,cP⟩ := glue hc hp hw v
  have ho' : π.On none (before (-m)) := ⟨before_layer _ _,by
    rw [hπ.1.2.1]; exact Windows.before_iff.mpr h0,by
    rw [hπ.1.2.2]; exact Windows.before_iff.mpr (by linarith)⟩
  refine ⟨p.join w,⟨gP.1,?_⟩,?_,fun d hd => (join_sites hc hp hw).1 d ?_⟩
  · have := gP.2.1
    cases J <;> simpa only [this,Windows.Offered] using op
  · have e1 := cost_split hc hπ.1.1 ho' v
    rw [cost_at gP.1.2.1 gP.1.2.2,cost_at hp.1.2.1 hp.1.2.2] at cP
    rw [cost_at hu.1.2.1 hu.1.2.2] at cu
    rw [cost_at hπ.1.2.1 hπ.1.2.2] at e1
    linarith
  · rwa [← hp.1.2.1]

theorem exit_fill (hs : s.Admissible) (hπ : s.Runs none J π c') {x η B m : ℝ}
    (hx : s.best J - x*B ≤ c' + π.reward) (h0 : m ≤ s.rest) (hm : 0 ≤ m)
    (h : ∃ u w, Endpoints s.axis none (before (-s.cut.1)) (before m) π.start i u ∧
      (∃ y, Endpoints s.axis none (before m) (before s.rest) i y w) ∧
      u.cost v ≤ (π.restrict π.first (before m)).cost v + η*B ∧
      w.cost v ≤ (π.restrict (before m) π.last).cost v + η*B) :
    s.exit m i ≠ ⊥ ∧ ∀ p, BestExit s m i p → ∃ P, s.Runs none J P c' ∧
      s.best J - (x+2*η)*B ≤ c' + P.reward ∧
      ∀ d ∈ Icc (before m) p.last, P.site d = p.site d := by
  have hc := cutting s.axis
  have ht := hs.time.1
  obtain ⟨u,w,hu,⟨y,hw⟩,cu,cw⟩ := h
  have h1 := Windows.le_exit hs (by linarith) h0 hw
  refine ⟨fun e => absurd (le_bot_iff.mp (e ▸ h1)) WithBot.coe_ne_bot,fun p ⟨hp,ep⟩ => ?_⟩
  rw [ep] at h1
  have h2 : (w.reward:ℝ) ≤ p.reward := WithBot.coe_le_coe.mp h1
  obtain ⟨gP,cP⟩ := glue hc hu hp v
  have ho' : π.On none (before m) := ⟨before_layer _ _,by
    rw [hπ.1.2.1]; exact Windows.before_iff.mpr (by linarith),by
    rw [hπ.1.2.2]; exact Windows.before_iff.mpr h0⟩
  refine ⟨u.join p,⟨gP.1,?_⟩,?_,fun d hd => (join_sites hc hu hp).2 d ?_⟩
  · have := gP.2.1
    have ho := hπ.2
    cases J <;> simpa only [this] using ho
  · have e1 := cost_split hc hπ.1.1 ho' v
    rw [cost_at gP.1.2.1 gP.1.2.2,cost_at hp.1.2.1 hp.1.2.2] at cP
    rw [cost_at hw.1.2.1 hw.1.2.2] at cw
    rw [cost_at hπ.1.2.1 hπ.1.2.2] at e1
    linarith
  · rwa [← hp.1.2.2]

end TetrominoDeposition.Exchange.Match
