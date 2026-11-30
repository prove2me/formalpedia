-- Prove2me | Theorems.hex_e6.hex_2a.Thm_Formalism_MainNotions_StandardLattice_partial_product_bounds
-- name    : Formalism.MainNotions.StandardLattice.partial_product_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:50:58.913338+00:00
-- url     : https://prove2.me/theorems/e62a7067-ea8d-58cc-99c8-9f8aab8a777c
-- title:
--   Standard Lattice: partial product bounds
-- statement:
--   The Standard Lattice construction uses the partial product bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L185-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaFiveOneOfTheoremTwo.lean#L185-L204

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.partial_product_bounds (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (k n : ℕ) :
    1 - 2 * y ^ (k + 1) + 2 * y ^ (k + n + 1) ≤ ∏ j ∈ Ioc k (k + n), (1 - y ^ j) ∧
      ∏ j ∈ Ioc k (k + n), (1 - y ^ j) ≤ 1 ∧ 0 ≤ ∏ j ∈ Ioc k (k + n), (1 - y ^ j) := by sorry
