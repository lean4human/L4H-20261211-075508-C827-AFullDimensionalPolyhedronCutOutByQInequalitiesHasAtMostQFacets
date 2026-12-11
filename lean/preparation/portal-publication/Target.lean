import Mathlib

/-- Relative facet of `T`: a nonempty exposed face `T ∩ {φ = 0}` (with the real affine
form `φ ≥ 0` on `T`) whose affine dimension is one less than that of `T`. -/
def IsRelFacet {V : Type*} [AddCommGroup V] [Module ℝ V] (T F : Set V) : Prop :=
  F.Nonempty ∧ ∃ φ : V →ᵃ[ℝ] ℝ, (∀ x ∈ T, 0 ≤ φ x) ∧ F = T ∩ {x | φ x = 0} ∧
    Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ T)

/-- Lemma 2 (Ma–Zhang): a full-dimensional polyhedron in a finite-dimensional real
affine space, defined by `q` affine inequalities, has at most `q` facets. -/
def wishpool_target_prop : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (q : ℕ) (φ : Fin q → E →ᵃ[ℝ] ℝ),
    affineSpan ℝ {x : E | ∀ i, 0 ≤ φ i x} = ⊤ →
      {F : Set E | IsRelFacet {x : E | ∀ i, 0 ≤ φ i x} F}.encard ≤ (q : ℕ∞)
