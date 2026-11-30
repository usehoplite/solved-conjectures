import Conjectures.SmallQuasiKernel.TerminalSafeBatch
import Conjectures.SmallQuasiKernel.SplitTournament

/-! Oriented-core restoration for terminal row-comparable digraphs. -/
namespace SmallQuasiKernel.TerminalComparable

open TerminalSafeBatch
universe u
variable {V : Type u} {G : Digraph V} {M : Set V} {r : V}

def coreSplit (G : Digraph V) (M : Set V) : Digraph V where
  Adj x y := G.Adj x y ∧ x ∈ M

def CoreKing (G : Digraph V) (M : Set V) (r : V) : Prop :=
  ∀ m ∈ M, r = m ∨ G.Adj r m ∨ ∃ x ∈ M, G.Adj r x ∧ G.Adj x m

def missed (G : Digraph V) (M : Set V) (r : V) : Set V :=
  {v | v ∉ M ∧ ¬Reaches₂ (coreSplit G M) {r} v}

def canonical (G : Digraph V) (M : Set V) (r : V) : Set V :=
  {r} ∪ missed G M r

theorem king_reaches_core (hr : r ∈ M) (hk : CoreKing G M r) {m : V}
    (hm : m ∈ M) : Reaches₂ (coreSplit G M) {r} m := by
  refine ⟨r, Set.mem_singleton r, ?_⟩
  rcases hk m hm with h | h | ⟨x, hx, hrx, hxm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, hr⟩)
  · exact Or.inr (Or.inr ⟨x, ⟨hrx, hr⟩, ⟨hxm, hx⟩⟩)

theorem missed_not_forward (hr : r ∈ M) {u : V} (hu : u ∈ missed G M r) :
    ¬G.Adj r u := by
  intro h
  exact hu.2 ⟨r, Set.mem_singleton r, Or.inr (Or.inl ⟨h, hr⟩)⟩

theorem missed_not_reverse (hl : Loopless G) (hp : ComparableRows G)
    (hc : Core G M) (ho : ∀ a ∈ M, ∀ b ∈ M, ¬(G.Adj a b ∧ G.Adj b a))
    (hr : r ∈ M) (hk : CoreKing G M r) {u : V} (hu : u ∈ missed G M r) :
    ¬G.Adj u r := by
  intro hur
  obtain ⟨m, hm, hum⟩ := hc.dominates u
  have hmr : G.Adj m r := hum hur
  have hrm : ¬G.Adj r m := fun h => ho r hr m hm ⟨h, hmr⟩
  have hne : r ≠ m := fun he => hl r (he ▸ hmr)
  obtain he | he | ⟨x, hx, hrx, hxm⟩ := hk m hm
  · exact hne he
  · exact hrm he
  · have hxu : ¬G.Adj x u := by
      intro h
      exact hu.2 ⟨r, Set.mem_singleton r,
        Or.inr (Or.inr ⟨x, ⟨hrx, hr⟩, ⟨h, hx⟩⟩)⟩
    have hux : ¬G.Adj u x := fun h => ho x hx m hm ⟨hxm, hum h⟩
    have humissing : ¬G.Adj u m := fun h => hl m (hum h)
    have huxne : u ≠ x := fun he => humissing (he ▸ hxm)
    rcases hp u x huxne hux hxu with h | h
    · exact ho r hr x hx ⟨hrx, h hur⟩
    · exact humissing (h hxm)

theorem missed_row_subset (hl : Loopless G) (hp : ComparableRows G)
    (hc : Core G M) (ho : ∀ a ∈ M, ∀ b ∈ M, ¬(G.Adj a b ∧ G.Adj b a))
    (hr : r ∈ M) (hk : CoreKing G M r) {u : V} (hu : u ∈ missed G M r) :
    row G u ⊆ row G r := by
  have hne : u ≠ r := fun he => hu.1 (he ▸ hr)
  rcases hp u r hne (missed_not_reverse hl hp hc ho hr hk hu)
      (missed_not_forward hr hu) with h | h
  · exact h
  · exact hc.maximal r hr u h

theorem canonical_independent (hl : Loopless G) (hp : ComparableRows G)
    (hc : Core G M) (ho : ∀ a ∈ M, ∀ b ∈ M, ¬(G.Adj a b ∧ G.Adj b a))
    (hr : r ∈ M) (hk : CoreKing G M r) : Independent G (canonical G M r) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy] at hxy
    exact hl r hxy
  · exact missed_not_forward hr hy (Set.mem_singleton_iff.mp hx ▸ hxy)
  · exact missed_not_reverse hl hp hc ho hr hk hx (Set.mem_singleton_iff.mp hy ▸ hxy)
  · exact missed_not_forward hr hy (missed_row_subset hl hp hc ho hr hk hx hxy)

theorem split_reaches_lift {Q : Set V} {v : V}
    (h : Reaches₂ (coreSplit G M) Q v) : Reaches₂ G Q v := by
  obtain ⟨q, hq, he | he | ⟨x, hqx, hxv⟩⟩ := h
  · exact ⟨q, hq, Or.inl he⟩
  · exact ⟨q, hq, Or.inr (Or.inl he.1)⟩
  · exact ⟨q, hq, Or.inr (Or.inr ⟨x, hqx.1, hxv.1⟩)⟩

theorem canonical_complete (hr : r ∈ M) (hk : CoreKing G M r) :
    ∀ v, Reaches₂ G (canonical G M r) v := by
  intro v
  by_cases hv : Reaches₂ (coreSplit G M) {r} v
  · exact reaches₂_mono Set.subset_union_left (split_reaches_lift hv)
  · have hvm : v ∉ M := fun hm => hv (king_reaches_core hr hk hm)
    exact ⟨v, Or.inr ⟨hvm, hv⟩, Or.inl rfl⟩

theorem canonical_isQuasiKernel (hl : Loopless G) (hp : ComparableRows G)
    (hc : Core G M) (ho : ∀ a ∈ M, ∀ b ∈ M, ¬(G.Adj a b ∧ G.Adj b a))
    (hr : r ∈ M) (hk : CoreKing G M r) : IsQuasiKernel G (canonical G M r) :=
  ⟨canonical_independent hl hp hc ho hr hk, canonical_complete hr hk⟩


theorem coreSplit_sourceFree (hs : SourceFree G) (hc : Core G M) :
    SourceFree (coreSplit G M) := by
  intro v
  obtain ⟨m, hm, hmv⟩ := core_predecessor hs hc v
  exact ⟨m, hmv, hm⟩

theorem canonical_card_le :
    (canonical G M r).ncard ≤ 1 + Nat.card {v // v ∉ M ∧
      ¬Reaches₂ (coreSplit G M) {r} v} := by
  change (canonical G M r).ncard ≤ 1 + (missed G M r).ncard
  simpa only [canonical, Set.ncard_singleton] using
    Set.ncard_union_le ({r} : Set V) (missed G M r)

theorem canonical_small_of_budget [Finite V]
    (hl : Loopless G) (hp : ComparableRows G) (hc : Core G M)
    (ho : ∀ a ∈ M, ∀ b ∈ M, ¬(G.Adj a b ∧ G.Adj b a))
    (hr : r ∈ M) (hk : CoreKing G M r)
    (hbudget : 2 * (1 + Nat.card {v // v ∉ M ∧
      ¬Reaches₂ (coreSplit G M) {r} v}) ≤ Nat.card V) :
    HasSmallQuasiKernel G := by
  exact ⟨canonical G M r, canonical_isQuasiKernel hl hp hc ho hr hk,
    (Nat.mul_le_mul_left 2 canonical_card_le).trans hbudget⟩

theorem quasiKernel_lift {D H : Digraph V} {Q : Set V}
    (hsub : Subgraph H D) (hadj : SameAdjacency H D)
    (hq : IsQuasiKernel H Q) : IsQuasiKernel D Q := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases (hadj x y).mpr (Or.inl hxy) with h | h
    · exact hq.1 x hx y hy h
    · exact hq.1 y hy x hx h
  · intro v
    obtain ⟨q, hmem, he | he | ⟨x, hqx, hxv⟩⟩ := hq.2 v
    · exact ⟨q, hmem, Or.inl he⟩
    · exact ⟨q, hmem, Or.inr (Or.inl (hsub q v he))⟩
    · exact ⟨q, hmem, Or.inr (Or.inr ⟨x, hsub q x hqx, hsub x v hxv⟩)⟩

theorem coreSplit_loopless (hl : Loopless G) : Loopless (coreSplit G M) :=
  fun v h => hl v h.1

theorem coreSplit_total (hp : ComparableRows G) (hc : Core G M) :
    ∀ x ∈ M, ∀ y ∈ M, x ≠ y →
      (coreSplit G M).Adj x y ∨ (coreSplit G M).Adj y x := by
  intro x hx y hy hne
  rcases core_semicomplete hp hc hx hy hne with h | h
  · exact Or.inl ⟨h, hx⟩
  · exact Or.inr ⟨h, hy⟩

theorem coreKing_lift (hk : CoreKing (coreSplit G M) M r) : CoreKing G M r := by
  intro m hm
  rcases hk m hm with h | h | ⟨x, hx, hrx, hxm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr ⟨x, hx, hrx.1, hxm.1⟩)

theorem orientedCore_hasSmallQuasiKernel [Finite V] [Nonempty V]
    (hl : Loopless G) (hs : SourceFree G) (hp : ComparableRows G)
    (hc : Core G M)
    (ho : ∀ a ∈ M, ∀ b ∈ M, ¬(G.Adj a b ∧ G.Adj b a)) :
    HasSmallQuasiKernel G := by
  obtain ⟨r, hr, hk, hb⟩ := SplitTournament.canonical (coreSplit G M) M
    (coreSplit_loopless hl) (coreSplit_sourceFree hs hc)
    (fun _ _ h => h.2) (coreSplit_total hp hc)
  exact canonical_small_of_budget hl hp hc ho hr (coreKing_lift hk) hb

/-- The half-size theorem for terminal row-comparable graphs, not general SQK. -/
theorem hasSmallQuasiKernel [Finite V] (D : Digraph V)
    (hl : Loopless D) (hs : SourceFree D) (hp : ComparableRows D) :
    HasSmallQuasiKernel D := by
  cases isEmpty_or_nonempty V with
  | inl h => exact hasSmallQuasiKernel_of_isEmpty D
  | inr h =>
    obtain ⟨H, M, had, hc, ho | ⟨b, hb, hsize⟩⟩ :=
      exists_terminal_core D hl hs hp
    · have hH : Loopless H := fun v hv => hl v (had.1 v v hv)
      obtain ⟨Q, hQ, hsize⟩ :=
        orientedCore_hasSmallQuasiKernel hH had.2.2.1 had.2.2.2 hc ho
      exact ⟨Q, quasiKernel_lift had.1 had.2.1 hQ, hsize⟩
    · exact ⟨{b}, hb, hsize⟩

end SmallQuasiKernel.TerminalComparable
