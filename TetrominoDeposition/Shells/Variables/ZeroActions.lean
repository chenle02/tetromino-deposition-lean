/-
Le Chen. Empty, insertion and shift histories at time zero. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Passive

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ Tag)
open scoped Classical
variable {X : AxisZ} {o : ZeroOption} {a b c d : Layer} {x : ℤ} {z : Option Tag}

lemma at_zero_action (hc : time c = 0) (hr : Required X o x c d z) :
    (∃ s, o = some (some x,s) ∧ c = before 0 ∧ d = between ∧ z = some (x,true)) ∨
    (∃ j, o = some (j,true) ∧ c = between ∧ d = after 0 ∧ z = none) := by
  rcases hr with ⟨t,e,ht,rfl,_⟩|hr
  · have ht₀ : t = 0 := hc
    simp [ht₀, Launch, Graphical.ring] at ht
  · exact hr

lemma inside_zero (ha : time a = 0) (hb : time b = 0)
    (hl : a ≤ c) (hu : d ≤ b) (hr : Required X o x c d z) : time c = 0 := by
  have ht := required_layers hr
  exact le_antisymm ((time_mono (ht.1.le.trans hu)).trans hb.le) (ha.ge.trans (time_mono hl))

def idle (a b : Layer) (x : ℤ) : History := ⟨a,b,x,[]⟩

lemma idle_valid (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b)
    (h : ∀ c d z, a ≤ c → d ≤ b → ¬Required X o x c d z) :
    Endpoints X o a b x x (idle a b x) := by
  refine ⟨⟨⟨ha,hb,hab,List.Pairwise.nil,?_,?_⟩,rfl,rfl⟩,rfl,rfl⟩
  · simp [idle]
  · exact fun c d z h1 h2 hr => (h c d z h1 h2 hr).elim

lemma identity_valid (X : AxisZ) (ha : IsLayer o a) (x : ℤ) :
    Endpoints X o a a x x (idle a a x) :=
  idle_valid ha ha le_rfl fun _ _ _ hl hu hr =>
    (required_layers hr).1.not_ge (hu.trans hl)

def singleAction (a b : Layer) (x : ℤ) (z : Option Tag) (j : ℤ) : History :=
  ⟨a,b,x,[⟨b,z,j⟩]⟩

lemma single_valid {j : ℤ} (hr : Required X o x a b z)
    (hm : Decision.Allowed ⟨b,z,j⟩)
    (hu : ∀ c d z', a ≤ c → d ≤ b → Required X o x c d z' → d = b ∧ z' = z) :
    Endpoints X o a b x (x+j) (singleAction a b x z j) := by
  obtain ⟨hle,_,ha,hb⟩ := required_layers hr
  let p := singleAction a b x z j
  have hs (c) (hc : c < b) : p.site c = x := by
    simp [p,singleAction,History.site,History.word,hc.not_ge,Cell.tracedSites]
  refine ⟨⟨⟨ha,hb,hle.le,by simp [singleAction],?_,?_⟩,rfl,rfl⟩,rfl,?_⟩
  · intro e he
    have he' : e = ⟨b,z,j⟩ := List.mem_singleton.mp he
    subst e
    refine ⟨hm,le_rfl,a,le_rfl,?_⟩
    change Required X o (p.site a) a b z
    rwa [hs a hle]
  · intro c d z' h1 h2 he
    have hcb : c < b := (required_layers he).1.trans_le h2
    change Required X o (p.site c) c d z' at he
    rw [hs c hcb] at he
    obtain ⟨rfl,rfl⟩ := hu c d z' h1 h2 he
    exact ⟨⟨d,z',j⟩,List.mem_singleton_self _,rfl,rfl⟩
  · simp [singleAction,History.finish,History.site,History.word,List.takeWhile,Cell.tracedSites]

end TetrominoDeposition.Shells.Variables
