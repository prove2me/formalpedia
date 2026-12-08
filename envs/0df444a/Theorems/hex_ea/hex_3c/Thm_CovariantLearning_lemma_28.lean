-- Prove2me | Theorems.hex_ea.hex_3c.Thm_CovariantLearning_lemma_28
-- name    : CovariantLearning.lemma_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:05.743061+00:00
-- url     : https://prove2.me/theorems/ea3cc749-c90c-5e54-af5c-ff7a523f86fa
-- title:
--   Lemma 28 — covariant Kretschmann–Schlingemann–Werner bound d_Stin² ≤ 4 d_⋄
-- statement:
--   **Lemma 28** (Kretschmann–Schlingemann–Werner theorem for G-covariant channels), arXiv:2609.39280v1, p. 79. For G-covariant channels `Λ₁, Λ₂` and G-covariant Stinespring isometries `W₁ ∈ Dil_G(Λ₁)`, `W₂ ∈ Dil_G(Λ₂)` with the common environment `E = I ⊗ Ō`, `d_Stin([W₁], [W₂])² ≤ 4 d_⋄(Λ₁, Λ₂)`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: d_Stin([W₁],[W₂]) = inf_{V ∈ U_G(E)} ‖W₁ − (V ⊗ 1)W₂‖_∞ → sInf over the (nonempty, bounded below) set of these operator norms, U_G(E) for U₁ ⊗ Ū₂ on E = I ⊗ Ō; reason: same quantity
-- source:
--   arXiv:2609.39280v1, Lemma 28, p. 79

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 28** (Kretschmann–Schlingemann–Werner theorem for G-covariant channels),
arXiv:2609.39280v1, p. 79. For G-covariant channels `Λ₁, Λ₂` and G-covariant Stinespring
isometries `W₁ ∈ Dil_G(Λ₁)`, `W₂ ∈ Dil_G(Λ₂)` with the common environment `E = I ⊗ Ō`,
`d_Stin([W₁], [W₂])² ≤ 4 d_⋄(Λ₁, Λ₂)`. -/
theorem lemma_28 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (U₁ : G →* UMat ι) (U₂ : G →* UMat κ) (hU₁ : Continuous fun g => rm U₁ g)
    (hU₂ : Continuous fun g => rm U₂ g) (Λ₁ Λ₂ : LMap ι κ)
    (h₁ : Λ₁ ∈ covChan (rm U₁) (rm U₂)) (h₂ : Λ₂ ∈ covChan (rm U₁) (rm U₂))
    (W₁ W₂ : Matrix ((ι × κ) × κ) ι ℂ) (hW₁ : W₁ ∈ dilG (rm U₁) (rm U₂) Λ₁)
    (hW₂ : W₂ ∈ dilG (rm U₁) (rm U₂) Λ₂) :
    dStin (rm U₁) (rm U₂) W₁ W₂ ^ 2 ≤ 4 * dDiamond Λ₁ Λ₂ := by sorry

end CovariantLearning
