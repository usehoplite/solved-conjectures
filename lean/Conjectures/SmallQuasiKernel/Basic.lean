import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Set.Card

/-!
# Exact small quasi-kernel target

Arcs point from the quasi-kernel towards the vertices it reaches. Digons are
allowed. Mathlib digraphs permit loops, so looplessness is an explicit hypothesis.
The conjecture below is a proposition, not an assumed theorem.
-/

namespace SmallQuasiKernel

universe u

variable {V : Type u}

/-- No vertex has a loop. -/
def Loopless (G : Digraph V) : Prop := ∀ v, ¬G.Adj v v

/-- Independence excludes arcs in either direction, including loops. -/
def Independent (G : Digraph V) (Q : Set V) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ¬G.Adj x y

/-- Every vertex has an incoming arc. -/
def SourceFree (G : Digraph V) : Prop := ∀ v, ∃ u, G.Adj u v

/-- Vertices with no incoming arcs. -/
def sources (G : Digraph V) : Set V := {v | ∀ u, ¬G.Adj u v}

/-- Reachability from `Q` by zero, one, or two outward arcs. -/
def Reaches₂ (G : Digraph V) (Q : Set V) (v : V) : Prop :=
  ∃ q ∈ Q, q = v ∨ G.Adj q v ∨ ∃ m, G.Adj q m ∧ G.Adj m v

/-- An independent set reaching every vertex by at most two outward arcs. -/
def IsQuasiKernel (G : Digraph V) (Q : Set V) : Prop :=
  Independent G Q ∧ ∀ v, Reaches₂ G Q v

/-- Open and closed out-neighborhoods, with no assumption on loops. -/
def outNeighbors (G : Digraph V) (S : Set V) : Set V :=
  {v | ∃ u ∈ S, G.Adj u v}

def closedOutNeighbors (G : Digraph V) (S : Set V) : Set V :=
  S ∪ outNeighbors G S

/-- The vertices left after deleting an independent set's closed out-neighborhood. -/
def residual (G : Digraph V) (I : Set V) : Set V :=
  (closedOutNeighbors G I)ᶜ

/-- The induced digraph retains exactly the ambient arcs between its vertices. -/
def induce (G : Digraph V) (S : Set V) : Digraph S where
  Adj x y := G.Adj x.1 y.1

/-- The half-size conclusion. It is used only on finite vertex types below. -/
def HasSmallQuasiKernel (G : Digraph V) : Prop :=
  ∃ Q : Set V, IsQuasiKernel G Q ∧ 2 * Q.ncard ≤ Nat.card V

/-- The full, still-open conjecture, including the empty finite vertex type. -/
def SmallQuasiKernelConjecture : Prop :=
  ∀ (V : Type u) [Finite V] (G : Digraph V),
    Loopless G → SourceFree G → HasSmallQuasiKernel G

theorem loopless_induce {G : Digraph V} (hG : Loopless G) (S : Set V) :
    Loopless (induce G S) :=
  fun v => hG v.1

theorem independent_singleton {G : Digraph V} (hG : Loopless G) (v : V) :
    Independent G {v} := by
  intro x hx y hy
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  exact hG v

theorem reaches₂_mono {G : Digraph V} {Q R : Set V} (hQR : Q ⊆ R)
    {v : V} (h : Reaches₂ G Q v) : Reaches₂ G R v := by
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, hQR hq, h⟩

theorem independent_image_induce {G : Digraph V} {S : Set V} {Q : Set S}
    (hQ : Independent (induce G S) Q) :
    Independent G (Subtype.val '' Q) := by
  rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩
  exact hQ x' hx' y' hy'

theorem reaches₂_image_induce {G : Digraph V} {S : Set V} {Q : Set S} {v : S}
    (h : Reaches₂ (induce G S) Q v) :
    Reaches₂ G (Subtype.val '' Q) v.1 := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q.1, ⟨q, hq, rfl⟩, ?_⟩
  rcases h with h | h | ⟨m, hqm, hmv⟩
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨m.1, hqm, hmv⟩)

theorem independent_sources (G : Digraph V) : Independent G (sources G) :=
  fun x _ _ hy => hy x

theorem sources_subset_quasiKernel {G : Digraph V} {Q : Set V}
    (hQ : IsQuasiKernel G Q) : sources G ⊆ Q := by
  intro v hv
  obtain ⟨q, hq, h⟩ := hQ.2 v
  rcases h with rfl | h | ⟨m, _, hmv⟩
  · exact hq
  · exact (hv q h).elim
  · exact (hv m hmv).elim

theorem sourceFree_iff_sources_empty (G : Digraph V) :
    SourceFree G ↔ sources G = ∅ := by
  classical
  constructor
  · intro hG
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨u, huv⟩ := hG v
    exact hv u huv
  · intro hG v
    by_contra h
    have hv : v ∈ sources G := by
      intro u huv
      exact h ⟨u, huv⟩
    rw [hG] at hv
    exact hv

theorem isQuasiKernel_empty [IsEmpty V] (G : Digraph V) :
    IsQuasiKernel G ∅ := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hx.elim
  · intro v
    exact isEmptyElim v

theorem hasSmallQuasiKernel_of_isEmpty [IsEmpty V] (G : Digraph V) :
    HasSmallQuasiKernel G := by
  exact ⟨∅, isQuasiKernel_empty G, by simp⟩

end SmallQuasiKernel
