-- Prove2me | Theorems.hex_f7.hex_be.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_charpoly_repGL
-- name    : Formalism.CyclotomicNorms.CycleTypeFiniteOrder.charpoly_repGL
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:53:52.496498+00:00
-- url     : https://prove2.me/theorems/f7be581a-12f2-46ea-aa4b-8d5e0accb177
-- title:
--   Cycle Type Finite Order: charpoly rep GL
-- statement:
--   The Cycle Type Finite Order construction uses the charpoly rep GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/IrreducibilityOfRestriction.lean#L414-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/IrreducibilityOfRestriction.lean#L414-L416

import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_91.hex_d3.Def_Formalism_GaloisIrreducibility_NoSolvableTransitive
import Definitions.hex_04.hex_f2.Def_Lemmata_GeneralBFactSecondBis_Imports
import Definitions.hex_9f.hex_9a.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_IrreducibilityOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open Formalism Formalism.CyclotomicNorms Formalism.CyclotomicNorms.CycleTypeFiniteOrder
variable {K : Type*} [Field K] {N : ℕ}

theorem Formalism.CyclotomicNorms.CycleTypeFiniteOrder.charpoly_repGL (A : GL (Fin N) K) :
    LinearMap.charpoly (repGL A) = (A : Matrix (Fin N) (Fin N) K).charpoly := by sorry
