import Conjectures.SmallQuasiKernel.Basic
import Mathlib.Order.Preorder.Finite

/-! Safe-batch structural reduction for the terminal row-comparability class.
This does not prove the general small quasi-kernel conjecture. -/
namespace SmallQuasiKernel.TerminalSafeBatch

universe u
variable {V : Type u}

def row (G : Digraph V) (v : V) : Set V := {w | G.Adj v w}

def ComparableRows (G : Digraph V) : Prop :=
  ∀ x y, x ≠ y → ¬G.Adj x y → ¬G.Adj y x →
    row G x ⊆ row G y ∨ row G y ⊆ row G x

def SameAdjacency (G H : Digraph V) : Prop :=
  ∀ x y, (G.Adj x y ∨ G.Adj y x) ↔ (H.Adj x y ∨ H.Adj y x)

def Subgraph (H G : Digraph V) : Prop := ∀ x y, H.Adj x y → G.Adj x y

def MaximalRow (G : Digraph V) (x : V) : Prop :=
  ∀ y, row G x ⊆ row G y → row G y ⊆ row G x

structure Core (G : Digraph V) (M : Set V) : Prop where
  maximal : ∀ x ∈ M, MaximalRow G x
  unique : ∀ x ∈ M, ∀ y ∈ M, row G x = row G y → x = y
  dominates : ∀ x, ∃ m ∈ M, row G x ⊆ row G m

theorem exists_maximal_row [Finite V] (G : Digraph V) (x : V) :
    ∃ m, row G x ⊆ row G m ∧ MaximalRow G m := by
  let S : Set (Set V) := {r | ∃ y, r = row G y ∧ row G x ⊆ r}
  obtain ⟨r, ⟨m, rfl, hxm⟩, hm⟩ :=
    (Set.toFinite S).exists_maximal ⟨row G x, x, rfl, Set.Subset.rfl⟩
  exact ⟨m, hxm, fun y hmy => hm ⟨y, rfl, hxm.trans hmy⟩ hmy⟩

theorem exists_core [Finite V] (G : Digraph V) : ∃ M, Core G M := by
  classical
  let S : Set (Set V) := {r | ∃ m, MaximalRow G m ∧ row G m = r}
  have hs : ∀ r : S, ∃ m, MaximalRow G m ∧ row G m = r.val := fun r => r.property
  choose f hf using hs
  let M : Set V := Set.range f
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro x ⟨r, rfl⟩
    exact (hf r).1
  · rintro x ⟨r, rfl⟩ y ⟨s, rfl⟩ he
    have : r = s := Subtype.ext ((hf r).2.symm.trans (he.trans (hf s).2))
    exact congrArg f this
  · intro x
    obtain ⟨m, hxm, hm⟩ := exists_maximal_row G x
    let r : S := ⟨row G m, m, hm, rfl⟩
    exact ⟨f r, ⟨r, rfl⟩, by rw [(hf r).2]; exact hxm⟩

theorem core_represents {G : Digraph V} {M : Set V}
    (hc : Core G M) {x : V} (hx : MaximalRow G x) :
    ∃! m, m ∈ M ∧ row G m = row G x := by
  obtain ⟨m, hm, hxm⟩ := hc.dominates x
  have he : row G m = row G x := Set.Subset.antisymm (hx m hxm) hxm
  refine ⟨m, ⟨hm, he⟩, ?_⟩
  intro y hy
  exact hc.unique y hy.1 m hm (hy.2.trans he.symm)

theorem core_semicomplete {G : Digraph V} {M : Set V}
    (hp : ComparableRows G) (hc : Core G M) {a b : V}
    (ha : a ∈ M) (hb : b ∈ M) (hne : a ≠ b) : G.Adj a b ∨ G.Adj b a := by
  by_contra hn
  have hab : ¬G.Adj a b := fun h => hn (Or.inl h)
  have hba : ¬G.Adj b a := fun h => hn (Or.inr h)
  rcases hp a b hne hab hba with h | h
  · exact hne (hc.unique a ha b hb (Set.Subset.antisymm h (hc.maximal a ha b h)))
  · exact hne (hc.unique a ha b hb (Set.Subset.antisymm (hc.maximal b hb a h) h))

theorem core_predecessor {G : Digraph V} {M : Set V}
    (hs : SourceFree G) (hc : Core G M) (v : V) : ∃ m ∈ M, G.Adj m v := by
  obtain ⟨x, hx⟩ := hs v
  obtain ⟨m, hm, hxm⟩ := hc.dominates x
  exact ⟨m, hm, hxm hx⟩

theorem core_sourceFree {G : Digraph V} {M : Set V}
    (hs : SourceFree G) (hc : Core G M) : SourceFree (induce G M) := by
  intro v
  obtain ⟨m, hm, hmv⟩ := core_predecessor hs hc v.val
  exact ⟨⟨m, hm⟩, hmv⟩

def batch (G : Digraph V) (a b : V) : Set V :=
  {z | row G z ⊆ row G a ∧ G.Adj z b}

def eraseBatch (G : Digraph V) (a b : V) : Digraph V where
  Adj x y := G.Adj x y ∧ ¬(x ∈ batch G a b ∧ y = b)

theorem batch_dichotomy {G : Digraph V} (hl : Loopless G)
    (hp : ComparableRows G) (a b : V) :
    (∀ z ∈ batch G a b, G.Adj b z) ∨
      (∀ t ∈ batch G b a, G.Adj a t) := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨⟨z, hz, hbz⟩, t, ht, hat⟩ := hn
  have hza : ¬G.Adj z a := fun h => hl a (hz.1 h)
  have htb : ¬G.Adj t b := fun h => hl b (ht.1 h)
  have hzt : z ≠ t := fun he => htb (he ▸ hz.2)
  have hnzt : ¬G.Adj z t := fun h => hat (hz.1 h)
  have hntz : ¬G.Adj t z := fun h => hbz (ht.1 h)
  rcases hp z t hzt hnzt hntz with h | h
  · exact htb (h hz.2)
  · exact hza (h ht.2)

theorem erase_subgraph (G : Digraph V) (a b : V) :
    Subgraph (eraseBatch G a b) G := fun _ _ h => h.1

theorem erase_containment {G : Digraph V} {a b p q : V}
    (h : row G p ⊆ row G q) :
    row (eraseBatch G a b) p ⊆ row (eraseBatch G a b) q := by
  rintro v ⟨hpv, hn⟩
  refine ⟨h hpv, ?_⟩
  rintro ⟨hq, rfl⟩
  exact hn ⟨⟨h.trans hq.1, hpv⟩, rfl⟩

theorem erase_adjacency {G : Digraph V} {a b : V} (hl : Loopless G)
    (hsafe : ∀ z ∈ batch G a b, G.Adj b z) :
    SameAdjacency (eraseBatch G a b) G := by
  intro x y
  constructor
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h.1
  · have keep_reverse : ∀ x y, G.Adj x y →
        (eraseBatch G a b).Adj x y ∨ (eraseBatch G a b).Adj y x := by
      intro x y h
      by_cases hd : x ∈ batch G a b ∧ y = b
      · obtain ⟨hx, rfl⟩ := hd
        exact Or.inr ⟨hsafe x hx, fun hh => hl _ (hh.1.2)⟩
      · exact Or.inl ⟨h, hd⟩
    rintro (h | h)
    · exact keep_reverse x y h
    · exact (keep_reverse y x h).symm

theorem erase_comparable {G : Digraph V} {a b : V} (hl : Loopless G)
    (hp : ComparableRows G) (hsafe : ∀ z ∈ batch G a b, G.Adj b z) :
    ComparableRows (eraseBatch G a b) := by
  intro x y hne hxy hyx
  have hn : ¬(G.Adj x y ∨ G.Adj y x) := by
    intro h
    rcases (erase_adjacency hl hsafe x y).mpr h with h | h
    · exact hxy h
    · exact hyx h
  rcases hp x y hne (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) with h | h
  · exact Or.inl (erase_containment h)
  · exact Or.inr (erase_containment h)


def arcs (G : Digraph V) : Set (V × V) := {e | G.Adj e.1 e.2}

def ofArcs (E : Set (V × V)) : Digraph V where
  Adj x y := (x, y) ∈ E

def Admissible (D H : Digraph V) : Prop :=
  Subgraph H D ∧ SameAdjacency H D ∧ SourceFree H ∧ ComparableRows H

theorem exists_arc_minimum [Finite V] (D : Digraph V)
    (hs : SourceFree D) (hp : ComparableRows D) :
    ∃ H, Admissible D H ∧
      ∀ K, Admissible D K → (arcs H).ncard ≤ (arcs K).ncard := by
  classical
  let S : Set (Set (V × V)) := {E | Admissible D (ofArcs E)}
  have hS : S.Nonempty := ⟨arcs D, (fun _ _ h => h), (fun _ _ => Iff.rfl), hs, hp⟩
  obtain ⟨E, hE, hmin⟩ := (Set.toFinite S).exists_minimalFor Set.ncard S hS
  refine ⟨ofArcs E, hE, ?_⟩
  intro K hK
  by_contra hn
  have hle : (arcs K).ncard ≤ E.ncard := Nat.le_of_lt (Nat.lt_of_not_ge hn)
  exact hn (hmin (show arcs K ∈ S from hK) hle)

theorem batch_forces_source [Finite V] {D H : Digraph V} {a b : V}
    (hl : Loopless H) (had : Admissible D H)
    (hmin : ∀ K, Admissible D K → (arcs H).ncard ≤ (arcs K).ncard)
    (hab : H.Adj a b) (hsafe : ∀ z ∈ batch H a b, H.Adj b z) :
    ∀ x, H.Adj x b → x ∈ batch H a b := by
  classical
  let K := eraseBatch H a b
  have hnot : ¬SourceFree K := by
    intro hsource
    have hk : Admissible D K := ⟨
      fun x y h => had.1 x y h.1,
      fun x y => (erase_adjacency hl hsafe x y).trans (had.2.1 x y),
      hsource, erase_comparable hl had.2.2.2 hsafe⟩
    have hstrict : arcs K ⊂ arcs H := by
      refine ⟨fun e he => he.1, ?_⟩
      intro hback
      have h := hback (show (a, b) ∈ arcs H from hab)
      exact h.2 ⟨⟨Set.Subset.rfl, hab⟩, rfl⟩
    exact (Nat.not_lt_of_ge (hmin K hk)) (Set.ncard_lt_ncard hstrict)
  have hb : ∀ x, ¬K.Adj x b := by
    by_contra hn
    push Not at hn
    apply hnot
    intro v
    by_cases hv : v = b
    · subst v
      exact hn
    · obtain ⟨x, hx⟩ := had.2.2.1 v
      exact ⟨x, hx, fun h => hv h.2⟩
  intro x hx
  by_contra hnx
  exact hb x ⟨hx, fun h => hnx h.1⟩

theorem safe_digon_singleton [Finite V] {D H : Digraph V} {M : Set V} {a b : V}
    (hD : Loopless D) (had : Admissible D H) (hc : Core H M)
    (hmin : ∀ K, Admissible D K → (arcs H).ncard ≤ (arcs K).ncard)
    (ha : a ∈ M) (hb : b ∈ M) (hab : H.Adj a b) (hba : H.Adj b a)
    (hsafe : ∀ z ∈ batch H a b, H.Adj b z) :
    IsQuasiKernel D {b} ∧ 2 * ({b} : Set V).ncard ≤ Nat.card V := by
  have hl : Loopless H := fun v hv => hD v (had.1 v v hv)
  have hall := batch_forces_source hl had hmin hab hsafe
  have hpred : ∀ m ∈ M, H.Adj m b → m = a := by
    intro m hm hmb
    have hsub := (hall m hmb).1
    exact hc.unique m hm a ha
      (Set.Subset.antisymm hsub (hc.maximal m hm a hsub))
  have hout : ∀ m ∈ M, m ≠ b → H.Adj b m := by
    intro m hm hne
    rcases core_semicomplete had.2.2.2 hc hb hm hne.symm with h | h
    · exact h
    · exact (hpred m hm h) ▸ hba
  refine ⟨⟨independent_singleton hD b, ?_⟩, ?_⟩
  · intro v
    obtain ⟨m, hm, hmv⟩ := core_predecessor had.2.2.1 hc v
    refine ⟨b, Set.mem_singleton b, Or.inr ?_⟩
    by_cases he : m = b
    · exact Or.inl (had.1 b v (he ▸ hmv))
    · exact Or.inr ⟨m, had.1 b m (hout m hm he), had.1 m v hmv⟩
  · have hne : a ≠ b := fun he => hl b (he ▸ hab)
    have hcard := Set.ncard_le_ncard (show ({a, b} : Set V) ⊆ Set.univ from Set.subset_univ _)
    simpa [Set.ncard_pair hne] using hcard

/-- A spanning terminal graph has either an oriented maximal-row core or a small
complete singleton in the original graph. All existence premises are discharged. -/
theorem exists_terminal_core [Finite V] (D : Digraph V)
    (hl : Loopless D) (hs : SourceFree D) (hp : ComparableRows D) :
    ∃ H M, Admissible D H ∧ Core H M ∧
      ((∀ a ∈ M, ∀ b ∈ M, ¬(H.Adj a b ∧ H.Adj b a)) ∨
        ∃ b, IsQuasiKernel D {b} ∧ 2 * ({b} : Set V).ncard ≤ Nat.card V) := by
  classical
  obtain ⟨H, had, hmin⟩ := exists_arc_minimum D hs hp
  obtain ⟨M, hc⟩ := exists_core H
  refine ⟨H, M, had, hc, ?_⟩
  by_cases hor : ∀ a ∈ M, ∀ b ∈ M, ¬(H.Adj a b ∧ H.Adj b a)
  · exact Or.inl hor
  · push Not at hor
    obtain ⟨a, ha, b, hb, hab, hba⟩ := hor
    have hH : Loopless H := fun v hv => hl v (had.1 v v hv)
    rcases batch_dichotomy hH had.2.2.2 a b with hsafe | hsafe
    · exact Or.inr ⟨b, safe_digon_singleton hl had hc hmin ha hb hab hba hsafe⟩
    · exact Or.inr ⟨a, safe_digon_singleton hl had hc hmin hb ha hba hab hsafe⟩

end SmallQuasiKernel.TerminalSafeBatch
