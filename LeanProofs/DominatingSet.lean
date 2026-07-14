import Mathlib

def IsDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj v u

def finPrefix (n γ : ℕ) : Set (Fin n) :=
  {i | i.val < γ}

def IsPrefixDominated (n γ : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  IsDominatingSet G (finPrefix n γ)

def finPrefixBi (n γ : ℕ) : Set (Fin n ⊕ Fin n) :=
  fun x =>
    match x with
    | Sum.inl i => i ∈ finPrefix n γ
    | Sum.inr i => i ∈ finPrefix n γ

def IsBiPrefixDominated (n γ : ℕ) (G : SimpleGraph ((Fin n) ⊕ (Fin n))) : Prop :=
  IsDominatingSet G (finPrefixBi n γ)
