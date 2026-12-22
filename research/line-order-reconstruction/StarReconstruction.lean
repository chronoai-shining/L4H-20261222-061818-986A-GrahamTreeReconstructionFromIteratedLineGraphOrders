import Mathlib
import Target

open SimpleGraph Sym2

namespace Graham

theorem order_zero {V : Type} (G : SimpleGraph V) : gardenOrder G 0 = Nat.card V := rfl

theorem order_one {V : Type} (G : SimpleGraph V) : gardenOrder G 1 = Nat.card G.edgeSet := rfl

theorem order_two {V : Type} (G : SimpleGraph V) : gardenOrder G 2 = Nat.card G.lineGraph.edgeSet := rfl

theorem complete_of_edge_card {V : Type} [Finite V] (G : SimpleGraph V)
    (h : Nat.card G.edgeSet = (Nat.card V).choose 2) : G = ⊤ := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, G.card_edgeSet, Nat.card_eq_fintype_card,
    ← card_edgeFinset_top_eq_card_choose_two] at h
  exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) h.ge)

theorem star_line_complete {V : Type} (r : V) : (starGraph r).lineGraph = ⊤ := by
  ext e f
  rcases e with ⟨⟨a,b⟩,he⟩
  rcases f with ⟨⟨c,d⟩,hf⟩
  rw [top_adj, lineGraph_adj_iff_exists]
  have h₁ := (starGraph_adj.mp ((starGraph r).mem_edgeSet.mp he)).2
  have h₂ := (starGraph_adj.mp ((starGraph r).mem_edgeSet.mp hf)).2
  refine and_iff_left_of_imp fun _ => ⟨r,?_,?_⟩
  · simpa [Sym2.mem_iff, eq_comm] using h₁
  · simpa [Sym2.mem_iff, eq_comm] using h₂

theorem complete_line_tree_star {V : Type} {G : SimpleGraph V} (tree : G.IsTree)
    (complete : G.lineGraph = ⊤) : ∃ r, G = starGraph r := by
  classical
  have intersects (a b x y : V) (hab : G.Adj a b) (hxy : G.Adj x y) :
      (a = x ∨ a = y) ∨ (b = x ∨ b = y) := by
    let e : G.edgeSet := ⟨s(a,b),G.mem_edgeSet.mpr hab⟩
    let f : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩
    by_cases he : e = f
    · have hv : a ∈ f.val := by rw [← he]; simp [e]
      exact Or.inl (Sym2.mem_iff.mp hv)
    · have adj : G.lineGraph.Adj e f := by rw [complete, top_adj]; exact he
      obtain ⟨w,hw₁,hw₂⟩ := (lineGraph_adj_iff_exists.mp adj).2
      rcases Sym2.mem_iff.mp hw₁ with eq | eq
      · exact .inl (eq ▸ (Sym2.mem_iff.mp hw₂))
      · exact .inr (eq ▸ (Sym2.mem_iff.mp hw₂))
  have allAt (r : V) (h : ∀ x y, G.Adj x y → x = r ∨ y = r) : G = starGraph r := by
    apply eq_starGraph_of_isUniversal_of_cliqueFree_three _ tree.isAcyclic.cliqueFree_three
    intro x hxr
    obtain ⟨y,hy⟩ := (tree.connected x r).nonempty_neighborSet_left hxr.symm
    have yr := (h x y hy).resolve_left hxr.symm
    exact yr ▸ (show G.Adj x y from hy).symm
  obtain ⟨r⟩ := tree.connected.nonempty
  by_cases hex : ∃ r a b, G.Adj r a ∧ G.Adj r b ∧ a ≠ b
  · obtain ⟨r,a,b,hra,hrb,hab⟩ := hex
    refine ⟨r,allAt r ?_⟩
    intro x y hxy
    by_contra! hn
    have ha := (intersects r a x y hra hxy).resolve_left (by tauto)
    have hb := (intersects r b x y hrb hxy).resolve_left (by tauto)
    have adj : G.Adj a b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hxy
      · exact hxy.symm
      · exact (hab rfl).elim
    exact tree.isAcyclic.cliqueFree_three {r,a,b} (is3Clique_triple_iff.mpr ⟨hra,hrb,adj⟩)
  · by_cases hed : ∃ a b, G.Adj a b
    · obtain ⟨a,b,hab⟩ := hed
      refine ⟨a, allAt a ?_⟩
      intro x y hxy
      by_contra! hn
      have hb := (intersects a b x y hab hxy).resolve_left (by tauto)
      rcases hb with eq | eq
      · subst x
        exact hex ⟨b,a,y,hab.symm,hxy,Ne.symm hn.2⟩
      · subst y
        exact hex ⟨b,a,x,hab.symm,hxy.symm,Ne.symm hn.1⟩
    · exact ⟨r,allAt r fun a b e => (hed ⟨a,b,e⟩).elim⟩

theorem star_reconstruction {V W : Type} [Finite V] [Finite W]
    (r : V) (G : SimpleGraph W) (tree : G.IsTree)
    (n : gardenOrder (starGraph r) 0 = gardenOrder G 0)
    (k : gardenOrder (starGraph r) 2 = gardenOrder G 2) :
    Nonempty (starGraph r ≃g G) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have starTree : (starGraph r).IsTree := ⟨connected_starGraph r,isAcyclic_starGraph r⟩
  have h₁ := (isTree_iff_connected_and_card (G := starGraph r)).mp starTree |>.2
  have h₂ := (isTree_iff_connected_and_card (G := G)).mp tree |>.2
  have ord : Nat.card V = Nat.card W := n
  have first : Nat.card (starGraph r).edgeSet = Nat.card G.edgeSet := by omega
  have max : Nat.card G.lineGraph.edgeSet = (Nat.card G.edgeSet).choose 2 := by
    rw [← first, ← order_two G, ← k, order_two, star_line_complete]
    let _ := Fintype.ofFinite (starGraph r).edgeSet
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet,
      card_edgeFinset_top_eq_card_choose_two]
  obtain ⟨s,rfl⟩ := complete_line_tree_star tree (complete_of_edge_card _ max)
  let e : V ≃ W := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using ord)
  let e' := e.trans (Equiv.swap (e r) s)
  have root : e' r = s := Equiv.swap_apply_left _ _
  refine ⟨⟨e',?_⟩⟩
  intro x y
  simp only [starGraph_adj, ← root, ne_eq, e'.apply_eq_iff_eq]

end Graham

#print axioms Graham.star_reconstruction
