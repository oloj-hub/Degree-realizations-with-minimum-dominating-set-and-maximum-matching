import MathLib
import LeanProofs.DominatingSet

def IsDegreeRealization {V : Type*} (G : SimpleGraph V) (d : V → ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard = d v

def SimpleGraph.IsPrefixDominatedRealization (n γ : ℕ)
(G : SimpleGraph (Fin n)) (d : Fin n → ℕ) : Prop :=
  IsDegreeRealization G d ∧ IsPrefixDominated n γ G

def SimpleGraph.IsBiPrefixDominatedRealization (n γ : ℕ) (G : SimpleGraph ((Fin n) ⊕ (Fin n)))
  (d : Fin n → ℕ) : Prop :=
  (IsBiPrefixDominated n γ G) ∧
  (G.IsBipartiteWith {Sum.inl i | i : Fin n} {Sum.inr i | i : Fin n}) ∧
  (∀ i, (G.neighborSet (Sum.inl i)).ncard = d i ∧ (G.neighborSet (Sum.inr i)).ncard = d i) ∧
  (∀ i, ¬ (G.Adj (Sum.inl i) (Sum.inr i)))

theorem SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inl {n : ℕ}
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

theorem SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inr {n : ℕ}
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


theorem isPrefixDominatedRealization_isBiPrefixDominatedRealization_iff
  {n γ : ℕ} {d : Fin n → ℕ} : (∃ G : SimpleGraph (Fin n), G.IsPrefixDominatedRealization n γ d) ↔
  (∃ Ĝ : SimpleGraph (Fin n ⊕ Fin n), Ĝ.IsBiPrefixDominatedRealization n γ d) := by
  constructor
  · intro h
    obtain ⟨G, hG⟩ := h
    have ⟨h1, h2⟩ := hG
    let Ĝ := G.bipartiteDoubleCover
    use Ĝ
    constructor
    · intro v
      cases v with
      | inl i =>
        have h3 := h2 i
        cases h3 with
        | inl h3' =>
          left
          exact h3'
        | inr h3' =>
          right
          have ⟨u, hu, hAdj⟩ := h3'
          use Sum.inr u
          constructor
          · exact hu
          · exact hAdj
      | inr i =>
        have h3 := h2 i
        cases h3 with
        | inl h3' =>
          left
          exact h3'
        | inr h3' =>
          right
          have ⟨u, hu, hAdj⟩ := h3'
          use Sum.inl u
          constructor
          · exact hu
          · exact hAdj
    · constructor
      · have h := G.isBipartiteWith_bipartiteDoubleCover
        grind
      · constructor
        · intro i
          constructor
          · rw [SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inl G i]
            exact h1 i
          · rw [SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inr G i]
            exact h1 i
        · intro i
          by_contra h
          have hAdj:
            G.Adj i i := by rw[SimpleGraph.adj_comm] at h; exact h
          simp at hAdj
  · intro h
    sorry
