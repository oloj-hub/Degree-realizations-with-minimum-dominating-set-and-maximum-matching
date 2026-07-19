import MathLib
import LeanProofs.DominatingSet

/-!
# Degree realization

This module defines a graph realizing a degree sequence and provides several definitions from
the paper. It also provides several basic lemmas about bipartiteDoubleCover from MathLib.

## Main definitions

* `SimpleGraph.IsDegreeRealization`: `G : SimpleGraph V` is a realization of `d : V → ℕ`
  if its vertices have degrees `d`.

* `SimpleGraph.IsBiDegreeRealization`: `G : SimpleGraph Fin n ⊕ Fin n` is a bi-realization
  of `d : Fin n → ℕ` if its bipartite with sides corresponding to `Fin n`
  and each side has degrees `d`.

* `SimpleGraph.IsPrefixDominatedRealization`: `G : SimpleGraph Fin n` is prefix `γ` dominated
  realization of `d : Fin n → ℕ` if it is a realization of `d` and
  its prefix of size `γ` is a dominating set.

* `SimpleGraph.IsBiPrefixDominatedRealization`: `G : SimpleGraph Fin n ⊕ Fin n` is bi-prefix `γ`
  dominated bi-realization of `d : Fin n → ℕ` if it has dominating set consisting of `γ` prefixes
  frim both sides, it is bi-realization of `d` and it has no "parallel" edges (i, i).
-/

def SimpleGraph.IsDegreeRealization {V : Type*} (G : SimpleGraph V) (d : V → ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard = d v

def SimpleGraph.IsBiDegreeRealization {n : ℕ} (G : SimpleGraph ((Fin n) ⊕ (Fin n)))
    (d : Fin n → ℕ) : Prop :=
  (G.IsBipartiteWith {Sum.inl i | i : Fin n} {Sum.inr i | i : Fin n}) ∧
  ∀ i : Fin n, (G.neighborSet (.inl i)).ncard = d i ∧ (G.neighborSet (.inr i)).ncard = d i

def SimpleGraph.IsPrefixDominatedRealization {n : ℕ}
    (G : SimpleGraph (Fin n)) (γ : ℕ) (d : Fin n → ℕ) : Prop :=
  G.IsDegreeRealization d ∧ G.IsPrefixDominated γ

def SimpleGraph.IsBiPrefixDominatedRealization {n : ℕ} (G : SimpleGraph ((Fin n) ⊕ (Fin n)))
  (γ : ℕ) (d : Fin n → ℕ) : Prop :=
  (G.IsBiPrefixDominated γ) ∧
  (G.IsBiDegreeRealization d) ∧
  (∀ i, ¬ (G.Adj (Sum.inl i) (Sum.inr i)))

lemma SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inl {n : ℕ}
    (G : SimpleGraph (Fin n)) (i : Fin n) :
  (G.bipartiteDoubleCover.neighborSet (Sum.inl i)).ncard = (G.neighborSet i).ncard := by
  have h :
      G.bipartiteDoubleCover.neighborSet (Sum.inl i) =
        Sum.inr '' G.neighborSet i := by
    ext x
    cases x with
    | inl j => simp
    | inr j => simp
  rw [h, Set.ncard_image_of_injective _ Sum.inr_injective]

lemma SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inr {n : ℕ}
(G : SimpleGraph (Fin n)) (i : Fin n) :
  (G.bipartiteDoubleCover.neighborSet (Sum.inr i)).ncard = (G.neighborSet i).ncard := by
  have h :
    G.bipartiteDoubleCover.neighborSet (Sum.inr i) =
      Sum.inl '' G.neighborSet i := by
    ext x
    cases x with
    | inl j => simp
    | inr j => simp
  rw [h, Set.ncard_image_of_injective _ Sum.inl_injective]
