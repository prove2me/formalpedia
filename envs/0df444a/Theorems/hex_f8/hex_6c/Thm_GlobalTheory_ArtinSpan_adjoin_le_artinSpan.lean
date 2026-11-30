-- Prove2me | Theorems.hex_f8.hex_6c.Thm_GlobalTheory_ArtinSpan_adjoin_le_artinSpan
-- name    : GlobalTheory.ArtinSpan.adjoin_le_artinSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:31:31.513649+00:00
-- url     : https://prove2.me/theorems/f86c02a0-ec22-4588-8529-45b368e53d67
-- title:
--   Artin Span: adjoin le artin Span
-- statement:
--   The Artin Span construction uses the adjoin le artin Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialReductionModElementary.lean#L78-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialReductionModElementary.lean#L78-L114

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArtinSpan
open Polynomial
variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q] {N : ℕ}

theorem GlobalTheory.ArtinSpan.adjoin_le_artinSpan (x : Fin N → Q) (hx : ∏ l, (X - C (x l)) = (X : Q[X]) ^ N)
    (j : ℕ) (hj : j ≤ N) :
    ∀ a ∈ Algebra.adjoin R (x '' {l | j ≤ (l : ℕ)}), a ∈ artinSpan R x j := by sorry
