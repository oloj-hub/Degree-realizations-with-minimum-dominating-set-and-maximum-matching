import Mathlib
import LeanProofs.DominatingSet
import LeanProofs.DegreeRealization

/-!
# Equivalence Lemma

This module proves Lemma 2.8 from the paper.

## Main Lemma
* `isPrefixDominatedRealization_isBiPrefixDominatedRealization_iff`: there exists a `γ : ℕ` prefix
  domintated realization `G : SimpleGraph (Fin n)` of `d : Fin n → ℕ` if and only if there exists a
  `γ` bi-prefix domintated bi-realization `Ĝ : SimpleGraph (Fin n ⊕ Fin n)` of `d`.
-/


noncomputable def transformBipartiteToGeneral {n : ℕ}
    (Ĝ : SimpleGraph (Fin n ⊕ Fin n)) :
    Matrix (Fin n) (Fin n) ℚ := by
  classical
  exact Matrix.of fun i j ↦
    ((if Ĝ.Adj (.inl i) (.inr j) then (1 : ℚ) else 0) +
      if Ĝ.Adj (.inl j) (.inr i) then 1 else 0) / 2

lemma HalfIntegrality {n : ℕ}
    (Ĝ : SimpleGraph (Fin n ⊕ Fin n)) :
    (∀ i j : Fin n, (transformBipartiteToGeneral Ĝ) i j = 0 ||
      (transformBipartiteToGeneral Ĝ) i j = 1/2 ||
      (transformBipartiteToGeneral Ĝ) i j = 1) := by
    intro i j
    rw[transformBipartiteToGeneral]
    simp
    grind

lemma Symmetry {n : ℕ}
    (Ĝ : SimpleGraph (Fin n ⊕ Fin n)) :
    (∀ i j : Fin n, transformBipartiteToGeneral Ĝ i j = transformBipartiteToGeneral Ĝ j i) := by
    intro i j
    rw[transformBipartiteToGeneral]
    simp
    grind

lemma DegreePreservation {n : ℕ} {d : Fin n → ℕ}
    (Ĝ : SimpleGraph (Fin n ⊕ Fin n)) :
    Ĝ.IsBiDegreeRealization d →
      ∀ i, ∑ j : Fin n, transformBipartiteToGeneral Ĝ i j = d i := by
  classical
  intro h i
  have indicator_sum (p : Fin n → Prop) :
      (∑ j : Fin n, if p j then (1 : ℚ) else 0) =
        (({j | p j} : Set (Fin n)).ncard : ℚ) := by
    rw [Finset.sum_boole]
    norm_cast
    rw [← Fintype.card_subtype p, ← Nat.card_eq_fintype_card]
    rfl
  have hleft_set :
      Ĝ.neighborSet (.inl i) =
        Sum.inr '' {j : Fin n | Ĝ.Adj (.inl i) (.inr j)} := by
    rw [SimpleGraph.isBipartiteWith_neighborSet h.left (by simp)]
    ext x
    rcases x with x | x <;> simp
  have hright_set :
      Ĝ.neighborSet (.inr i) =
        Sum.inl '' {j : Fin n | Ĝ.Adj (.inl j) (.inr i)} := by
    rw [SimpleGraph.isBipartiteWith_neighborSet' h.1 (by simp)]
    ext x
    rcases x with x | x <;> simp
  have hleft_card :
      ({j : Fin n | Ĝ.Adj (.inl i) (.inr j)} : Set (Fin n)).ncard =
        (Ĝ.neighborSet (.inl i)).ncard := by
    rw [hleft_set, Set.ncard_image_of_injective _ Sum.inr_injective]
  have hright_card :
      ({j : Fin n | Ĝ.Adj (.inl j) (.inr i)} : Set (Fin n)).ncard =
        (Ĝ.neighborSet (.inr i)).ncard := by
    rw [hright_set, Set.ncard_image_of_injective _ Sum.inl_injective]
  have hleft :
      (∑ j : Fin n,
        if Ĝ.Adj (.inl i) (.inr j) then (1 : ℚ) else 0) = d i := by
    rw [indicator_sum]
    norm_cast
    exact hleft_card.trans (h.right i).left
  have hright :
      (∑ j : Fin n,
        if Ĝ.Adj (.inl j) (.inr i) then (1 : ℚ) else 0) = d i := by
    rw [indicator_sum]
    norm_cast
    exact hright_card.trans (h.right i).right
  rw [transformBipartiteToGeneral]
  simp only [Matrix.of_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hleft, hright]
  norm_num

theorem isPrefixDominatedRealization_isBiPrefixDominatedRealization_iff
  {n γ : ℕ} {d : Fin n → ℕ} : (∃ G : SimpleGraph (Fin n), G.IsPrefixDominatedRealization γ d) ↔
  (∃ Ĝ : SimpleGraph (Fin n ⊕ Fin n), Ĝ.IsBiPrefixDominatedRealization γ d) := by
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
        constructor
        · grind
        · intro i
          constructor
          · rw [SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inl G i]
            exact h1 i
          · rw [SimpleGraph.card_neighbourSet_bipartiteDoubleCover_inr G i]
            exact h1 i
      · by_contra h
        have ⟨x, h⟩ : ∃ x : Fin n, Ĝ.Adj (Sum.inl x) (Sum.inr x) := by
          simpa [not_forall] using h
        have hAdj: G.Adj x x := by
          rw [SimpleGraph.adj_comm] at h
          exact h
        simp at hAdj
  · intro h
    sorry
