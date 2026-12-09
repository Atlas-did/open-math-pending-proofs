import Mathlib

/-!
# The 60-vertex counting step for C8-free fullerenes

This file formalizes the arithmetic core of the hand argument that a C8-free
fullerene has at least 60 vertices.

The planar inputs are kept as explicit hypotheses:

* a fullerene has exactly twelve pentagonal faces (Euler plus cubic degree sum);
* in a 3-connected plane graph, two distinct facial pentagons sharing an edge
  have no other common vertex, so `PentagonC8.two_pentagons_share_edge_yield_C8`
  would produce a C8;
* a C8-free fullerene therefore has no two pentagons sharing an edge, and in a
  cubic plane graph two faces meeting at a vertex share an edge, so its twelve
  pentagons are pairwise vertex-disjoint.

Given those hypotheses, twelve disjoint 5-element faces force at least 60
vertices. The file does not formalize planar embeddings, face boundaries, or
Euler's formula.
-/

open Finset

namespace SNC.Fullerene

/-- Euler plus the cubic degree sum and face sizes give exactly twelve
pentagons. `hEuler` is written as `V + F = E + 2`, the subtraction-free form of
`V - E + F = 2`; `hface` is `5*F5 + 6*F6 = 2*E`; `h3` is `3*V = 2*E`. -/
theorem fullerene_pentagon_count
    (V E F5 F6 : ℕ)
    (h3 : 3 * V = 2 * E)
    (hEuler : V + (F5 + F6) = E + 2)
    (hface : 5 * F5 + 6 * F6 = 2 * E) :
    F5 = 12 := by
  omega

/-- Twelve pairwise disjoint five-element sets cannot fit in fewer than 60
vertices. -/
theorem twelve_disjoint_five_sets_card_ge_sixty
    {V : Type*} [Fintype V] [DecidableEq V]
    (faces : Finset (Finset V))
    (hcard : faces.card = 12)
    (hsize : ∀ f ∈ faces, f.card = 5)
    (hdisj : ∀ f ∈ faces, ∀ g ∈ faces, f ≠ g → Disjoint f g) :
    60 ≤ Fintype.card V := by
  have hpd : (faces : Set (Finset V)).PairwiseDisjoint id := by
    intro f hf g hg hfg
    exact hdisj f hf g hg hfg
  have hunion : (faces.biUnion id).card = 60 := by
    rw [Finset.card_biUnion hpd]
    calc
      (∑ f ∈ faces, (id f).card) = ∑ _f ∈ faces, 5 := by
        exact Finset.sum_congr rfl (fun f hf => hsize f hf)
      _ = faces.card * 5 := by simp
      _ = 60 := by omega
  have hle : (faces.biUnion id).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- The same counting statement for a family indexed by `Fin 12`. -/
theorem twelve_indexed_disjoint_five_sets_card_ge_sixty
    {V : Type*} [Fintype V] [DecidableEq V]
    (face : Fin 12 → Finset V)
    (hsize : ∀ i, (face i).card = 5)
    (hdisj : ∀ i j, i ≠ j → Disjoint (face i) (face j)) :
    60 ≤ Fintype.card V := by
  classical
  let faces : Finset (Finset V) := univ.image face
  have hinj : Function.Injective face := by
    intro i j hij
    by_contra hne
    have hd : Disjoint (face i) (face j) := hdisj i j hne
    have hpos : 0 < (face i).card := by rw [hsize i]; norm_num
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hx' : x ∈ face j := by rwa [hij] at hx
    exact (Finset.disjoint_left.mp hd hx) hx'
  have hcard : faces.card = 12 := by
    rw [Finset.card_image_of_injective univ hinj]
    simp
  apply twelve_disjoint_five_sets_card_ge_sixty faces hcard
  · intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact hsize i
  · intro f hf g hg hfg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    exact hdisj i j (fun h => hfg (by rw [h]))

#print axioms fullerene_pentagon_count
#print axioms twelve_disjoint_five_sets_card_ge_sixty
#print axioms twelve_indexed_disjoint_five_sets_card_ge_sixty

end SNC.Fullerene

#print axioms SNC.Fullerene.fullerene_pentagon_count
#print axioms SNC.Fullerene.twelve_disjoint_five_sets_card_ge_sixty
#print axioms SNC.Fullerene.twelve_indexed_disjoint_five_sets_card_ge_sixty
