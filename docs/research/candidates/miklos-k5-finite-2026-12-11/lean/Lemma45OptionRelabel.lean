import MiklosK5.Lemma45Realization

/-!
Relabel an Option (Fin n) realization to Fin (n+1) by the equivalence
that sends none to the deleted column j and some r to j.succAbove r.
-/

namespace MiklosK5

/-- The vertex equivalence used to reinsert the deleted column. -/
noncomputable def optionColumnEquiv {n : ℕ} (j : Fin (n + 1)) :
    Option (Fin n) ≃ Fin (n + 1) :=
  (finSuccEquiv' j).symm

@[simp] theorem optionColumnEquiv_none {n : ℕ} (j : Fin (n + 1)) :
    optionColumnEquiv j none = j := rfl

@[simp] theorem optionColumnEquiv_some {n : ℕ} (j : Fin (n + 1)) (r : Fin n) :
    optionColumnEquiv j (some r) = j.succAbove r := rfl

/-- The graph isomorphism induced by a vertex equivalence. -/
noncomputable def mapEquivIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    G ≃g G.map e.toEmbedding :=
  RelIso.mk e (by
    intro a b
    exact SimpleGraph.map_adj_apply)

theorem map_neighborSet_ncard {V W : Type*} (e : V ≃ W)
    (G : SimpleGraph V) (x : V) :
    Nat.card ((G.map e.toEmbedding).neighborSet (e x)) =
      Nat.card (G.neighborSet x) := by
  change Nat.card ((G.map e.toEmbedding).neighborSet (e.toEmbedding x)) =
    Nat.card (G.neighborSet x)
  rw [SimpleGraph.neighborSet_map]
  rw [show (⇑e.toEmbedding '' G.neighborSet x) = (e '' G.neighborSet x) by
    ext y; simp [Equiv.toEmbedding_apply]]
  change (e '' G.neighborSet x).ncard = (G.neighborSet x).ncard
  rw [Set.ncard_image_of_injective _ e.injective]

theorem IsBackbone.map_equiv {V W : Type*} (e : V ≃ W)
    {G : SimpleGraph V} {P : List V} (h : IsBackbone G P) :
    IsBackbone (G.map e.toEmbedding) (P.map e) := by
  rcases h with ⟨hnodup, hchain, hdom⟩
  refine ⟨hnodup.map e.injective, ?_, ?_⟩
  · clear hnodup hdom
    induction hchain with
    | nil => exact ChainAdj.nil
    | single x => exact ChainAdj.single (e x)
    | cons hxy _ ih =>
        exact ChainAdj.cons (by
          exact (SimpleGraph.map_adj_apply (f := e.toEmbedding) (G := G)).2 hxy) ih
  · intro x hx
    have hx' : e.symm x ∉ P := by
      intro hmem
      apply hx
      exact List.mem_map.mpr ⟨e.symm x, hmem, by simp⟩
    obtain ⟨p, hp, hadj⟩ := hdom (e.symm x) hx'
    refine ⟨e p, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    simpa using (SimpleGraph.map_adj_apply (f := e.toEmbedding) (G := G)).2 hadj

theorem IsCaterpillar.map_equiv {V W : Type*} (e : V ≃ W)
    {G : SimpleGraph V} (h : IsCaterpillar G) :
    IsCaterpillar (G.map e.toEmbedding) := by
  rcases h with ⟨P, hP⟩
  exact ⟨P.map e, hP.map_equiv e⟩

/-- Reinsert the deleted column by relabelling an Option realization. -/
noncomputable def relabelOptionRealization {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (R : OptionCaterpillarRealization (restoredColumnMatrix D j)) :
    CaterpillarRealization D where
  G i := (R.G i).map (optionColumnEquiv j).toEmbedding
  degree_eq i v := by
    obtain ⟨x, rfl⟩ := (optionColumnEquiv j).surjective v
    rw [map_neighborSet_ncard]
    rw [R.degree_eq i x]
    cases x <;> simp [restoredColumnMatrix, optionColumnEquiv]
  tree i := by
    exact (mapEquivIso (optionColumnEquiv j) (R.G i)).isTree_iff.mp (R.tree i)
  caterpillar i := by
    exact (R.caterpillar i).map_equiv (optionColumnEquiv j)
  edge_disjoint i l hil u v h := by
    rcases h with ⟨h1, h2⟩
    rcases (SimpleGraph.map_adj (optionColumnEquiv j).toEmbedding (R.G i) u v).1 h1 with
      ⟨a, b, hab, hau, hbv⟩
    rcases (SimpleGraph.map_adj (optionColumnEquiv j).toEmbedding (R.G l) u v).1 h2 with
      ⟨a', b', ha'b', ha'u, hb'v⟩
    have haa : a = a' := (optionColumnEquiv j).injective (hau.trans ha'u.symm)
    have hbb : b = b' := (optionColumnEquiv j).injective (hbv.trans hb'v.symm)
    subst a'
    subst b'
    exact R.edge_disjoint i l hil a b ⟨hab, ha'b'⟩

/-- A chosen preimage of the lowered column under the reindexing. -/
noncomputable def attachVertexOfDeletion {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D) : Fin n :=
  Classical.choose
    (exists_reindexed_leaf_column_position X.deletion.j X.deletion.j1 X.deletion.hj1)

theorem attachVertexOfDeletion_spec {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D) :
    X.deletion.j.succAbove (attachVertexOfDeletion X) = X.deletion.j1 :=
  Classical.choose_spec
    (exists_reindexed_leaf_column_position X.deletion.j X.deletion.j1 X.deletion.hj1)

/-- A chosen backbone of a reduced realization color. -/
noncomputable def chosenBackbone {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D) (i : Fin k) : List (Fin n) :=
  Classical.choose (X.reduced.caterpillar i)

theorem chosenBackbone_is {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D) (i : Fin k) :
    IsBackbone (X.reduced.G i) (chosenBackbone X i) :=
  Classical.choose_spec (X.reduced.caterpillar i)

/-- Full Lemma 4.5 edit wrapper: given the reduced realization and the edit
witness, produce the larger realization on `Fin (n+1)`. -/
noncomputable def lemma45_lift_of_witness {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D)
    (W : Lemma45EditWitness X) : CaterpillarRealization D :=
  relabelOptionRealization X.deletion.j
    (lemma45_edit_constructs_option_realization X W)

#print axioms IsBackbone.map_equiv
#print axioms IsCaterpillar.map_equiv
#print axioms relabelOptionRealization
#print axioms lemma45_lift_of_witness

end MiklosK5
