-- Prove2me | Theorems.hex_e2.hex_d1.Thm_GlobalTheory_BSP_TopBasis_eq_zero_of_coeff
-- name    : GlobalTheory.BSP.TopBasis.eq_zero_of_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:28:35.801557+00:00
-- url     : https://prove2.me/theorems/e2d1b946-55c6-5f34-b822-4780b24c5402
-- title:
--   Top Basis: eq zero of coeff
-- statement:
--   The Top Basis construction uses the eq zero of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RegularAndBoundedTorsionOfAdicTopologicalBasis.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RegularAndBoundedTorsionOfAdicTopologicalBasis.lean#L19-L21

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_83.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Imports
import Definitions.hex_5c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularAndBoundedTorsionOfAdicTopologicalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BSP
variable {A Q : Type} [CommRing A] [CommRing Q] {i : A →+* Q} {J : Ideal A} {ι : Type}

theorem GlobalTheory.BSP.TopBasis.eq_zero_of_coeff (B : TopBasis i J ι) {x : Q} (h : ∀ k, B.c k x = 0) : x = 0 := by sorry
