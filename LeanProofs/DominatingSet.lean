import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Dominating set

This module defines a dominating set in a graph and has separate defenition for the case where
dominating set is a prefix.

## Main definitions

* `SimpleGraph.IsDominatingSet`: `G : SimpleGraph V` has dominating set `D : Set V` if
  any vertex of `G` is either in `D` or adjacent to a vertex in `D`.

* `SimpleGraph.IsPrefixDominated`: `G : SimpleGraph Fin n` has dominating set of size `γ`
  that is a prefix.

* `SimpleGraph.IsBiPrefixDominated`: `G : SimpleGraph Fin n ⊕ Fin n` has dominating set that
  consists of prefixes of sizes `γ` from both `Fin n`.
-/

def SimpleGraph.IsDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

def finPrefix (n γ : ℕ) : Set (Fin n) :=
  {i | i.val < γ}

def SimpleGraph.IsPrefixDominated {n : ℕ} (G : SimpleGraph (Fin n)) (γ : ℕ) : Prop :=
   G.IsDominatingSet (finPrefix n γ)

def finPrefixBi (n γ : ℕ) : Set (Fin n ⊕ Fin n) :=
  fun x =>
    match x with
    | Sum.inl i => i ∈ finPrefix n γ
    | Sum.inr i => i ∈ finPrefix n γ

def SimpleGraph.IsBiPrefixDominated {n : ℕ} (G : SimpleGraph ((Fin n) ⊕ (Fin n))) (γ : ℕ) : Prop :=
  G.IsDominatingSet (finPrefixBi n γ)
