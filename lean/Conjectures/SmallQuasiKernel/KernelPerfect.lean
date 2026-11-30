import Conjectures.SmallQuasiKernel.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Kernel-perfect designated sets

Supporting formalization of Ai–Liu–Peng, EJC 32(2) (2025), P2.53,
Lemmas 13–14, with all arcs reversed to the outward convention.
No half-size bound or new discovery is claimed.
-/

namespace SmallQuasiKernel

universe u
variable {V : Type u} {G : Digraph V} {P S K : Set V}

/-- A kernel of the designated induced set, in the outward convention. -/
def IsOutwardKernelOn (G : Digraph V) (S K : Set V) : Prop :=
  K ⊆ S ∧ Independent G K ∧ S ⊆ closedOutNeighbors G K

/-- Every induced subset of the designated set has an outward kernel. -/
def OutwardKernelPerfect (G : Digraph V) (P : Set V) : Prop :=
  ∀ S ⊆ P, ∃ K, IsOutwardKernelOn G S K

/-- The paper's open neighborhood excludes the designated set itself. -/
def externalOutNeighbors (G : Digraph V) (P : Set V) : Set V :=
  outNeighbors G P \ P

theorem outwardKernelPerfect_mono (hP : OutwardKernelPerfect G P) (hSP : S ⊆ P) :
    OutwardKernelPerfect G S :=
  fun T hT => hP T (hT.trans hSP)

theorem independent_outwardKernelPerfect (hP : Independent G P) :
    OutwardKernelPerfect G P := by
  intro S hS
  exact ⟨S, Set.Subset.rfl, fun x hx y hy => hP x (hS hx) y (hS hy),
    Set.subset_union_left⟩

/-- Extension step in Lemma 13: a vertex not reached in one step can be added. -/
theorem outwardKernelPerfect_insert (hG : Loopless G) (hP : OutwardKernelPerfect G P)
    {x : V} (hx : x ∉ closedOutNeighbors G P) :
    OutwardKernelPerfect G (insert x P) := by
  classical
  intro S hS
  by_cases hxS : x ∈ S
  · let T : Set V := {v ∈ S | v ≠ x ∧ ¬G.Adj x v}
    have hTP : T ⊆ P := by
      intro v hv
      rcases hS hv.1 with h | h
      · exact (hv.2.1 h).elim
      · exact h
    obtain ⟨K, hKT, hKI, hKC⟩ := hP T hTP
    refine ⟨insert x K, ?_, ?_, ?_⟩
    · intro v hv
      rcases hv with rfl | hv
      · exact hxS
      · exact (hKT hv).1
    · intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hG _ hab
      · exact (hKT hb).2.2 hab
      · exact hx (Or.inr ⟨a, hTP (hKT ha), hab⟩)
      · exact hKI a ha b hb hab
    · intro v hv
      by_cases hvx : v = x
      · exact Or.inl (Or.inl hvx)
      by_cases hxv : G.Adj x v
      · exact Or.inr ⟨x, Set.mem_insert x K, hxv⟩
      rcases hKC ⟨hv, hvx, hxv⟩ with h | ⟨k, hk, hkv⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨k, Or.inr hk, hkv⟩
  · apply hP S
    intro v hv
    rcases hS hv with rfl | hvP
    · exact (hxS hv).elim
    · exact hvP

/-- Finite maximal kernel-perfect extensions dominate their allowed region. -/
theorem exists_dominating_outwardKernelPerfect [Finite V] (hG : Loopless G)
    (hP : OutwardKernelPerfect G P) {U : Set V} (hPU : P ⊆ U) :
    ∃ S, P ⊆ S ∧ S ⊆ U ∧ OutwardKernelPerfect G S ∧
      U ⊆ closedOutNeighbors G S := by
  classical
  let F : Set (Set V) := {S | S ⊆ U ∧ OutwardKernelPerfect G S}
  obtain ⟨S, hPS, hS, hmax⟩ := (Set.toFinite F).exists_le_maximal
    (show P ∈ F from ⟨hPU, hP⟩)
  refine ⟨S, hPS, hS.1, hS.2, ?_⟩
  intro x hxU
  by_contra hx
  have hin : insert x S ∈ F :=
    ⟨Set.insert_subset hxU hS.1, outwardKernelPerfect_insert hG hS.2 hx⟩
  have hsub : insert x S ⊆ S := hmax hin (Set.subset_insert x S)
  exact hx (Or.inl (hsub (Set.mem_insert x S)))

/-- A kernel of a one-step dominating designated set is a global quasi-kernel. -/
theorem outwardKernelOn_isQuasiKernel (hK : IsOutwardKernelOn G S K)
    (hS : ∀ v, v ∈ closedOutNeighbors G S) : IsQuasiKernel G K := by
  refine ⟨hK.2.1, ?_⟩
  intro v
  rcases hS v with hv | ⟨s, hs, hsv⟩
  · rcases hK.2.2 hv with hvK | ⟨k, hk, hkv⟩
    · exact ⟨v, hvK, Or.inl rfl⟩
    · exact ⟨k, hk, Or.inr (Or.inl hkv)⟩
  · rcases hK.2.2 hs with hsK | ⟨k, hk, hks⟩
    · exact ⟨s, hsK, Or.inr (Or.inl hsv)⟩
    · exact ⟨k, hk, Or.inr (Or.inr ⟨s, hks, hsv⟩)⟩

/-- Ai–Liu–Peng Lemma 14, with outward reachability and external open neighborhood. -/
theorem exists_quasiKernel_covering_kernelPerfect [Finite V] (hG : Loopless G)
    (hP : OutwardKernelPerfect G P) :
    ∃ Q, IsQuasiKernel G Q ∧ P ⊆ closedOutNeighbors G Q ∧
      Disjoint Q (externalOutNeighbors G P) := by
  classical
  let U := (externalOutNeighbors G P)ᶜ
  have hPU : P ⊆ U := fun _ hv hforbid => hforbid.2 hv
  obtain ⟨S, hPS, hSU, hSP, hdom⟩ :=
    exists_dominating_outwardKernelPerfect hG hP hPU
  obtain ⟨Q, hQ⟩ := hSP S Set.Subset.rfl
  refine ⟨Q, outwardKernelOn_isQuasiKernel hQ ?_, hPS.trans hQ.2.2, ?_⟩
  · intro v
    by_cases hv : v ∈ U
    · exact hdom hv
    · have hforbid : v ∈ externalOutNeighbors G P := by
        by_contra hn
        exact hv hn
      obtain ⟨p, hp, hpv⟩ := hforbid.1
      exact Or.inr ⟨p, hPS hp, hpv⟩
  · exact Set.disjoint_left.mpr (fun q hq hforbid => hSU (hQ.1 hq) hforbid)

/-- Every designated pair is outward-kernel-perfect, including a digon or repeated vertex. -/
theorem outwardKernelPerfect_pair (hG : Loopless G) (a b : V) :
    OutwardKernelPerfect G {a, b} := by
  classical
  intro S hS
  by_cases ha : a ∈ S ∧ G.Adj a b
  · refine ⟨{a}, Set.singleton_subset_iff.mpr ha.1, independent_singleton hG a, ?_⟩
    intro v hv
    rcases hS hv with rfl | hvb
    · exact Or.inl (Set.mem_singleton _)
    · exact Or.inr ⟨a, Set.mem_singleton a, Set.mem_singleton_iff.mp hvb ▸ ha.2⟩
  by_cases hb : b ∈ S ∧ G.Adj b a
  · refine ⟨{b}, Set.singleton_subset_iff.mpr hb.1, independent_singleton hG b, ?_⟩
    intro v hv
    rcases hS hv with rfl | hvb
    · exact Or.inr ⟨b, Set.mem_singleton b, hb.2⟩
    · exact Or.inl hvb
  refine ⟨S, Set.Subset.rfl, ?_, Set.subset_union_left⟩
  intro x hx y hy hxy
  have hx' : x = a ∨ x = b := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hS hx
  have hy' : y = a ∨ y = b := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hS hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact hG _ hxy
  · exact ha ⟨hx, hxy⟩
  · exact hb ⟨hx, hxy⟩
  · exact hG _ hxy

/-- Any two vertices can be covered together in one outward step by a global quasi-kernel. -/
theorem exists_quasiKernel_covering_pair [Finite V] (hG : Loopless G) (a b : V) :
    ∃ Q, IsQuasiKernel G Q ∧ {a, b} ⊆ closedOutNeighbors G Q ∧
      Disjoint Q (externalOutNeighbors G {a, b}) :=
  exists_quasiKernel_covering_kernelPerfect hG (outwardKernelPerfect_pair hG a b)

theorem exists_quasiKernel_covering_vertex [Finite V] (hG : Loopless G) (v : V) :
    ∃ Q, IsQuasiKernel G Q ∧ v ∈ closedOutNeighbors G Q := by
  obtain ⟨Q, hQ, hcover, _⟩ := exists_quasiKernel_covering_pair hG v v
  exact ⟨Q, hQ, hcover (Set.mem_insert v {v})⟩

end SmallQuasiKernel
