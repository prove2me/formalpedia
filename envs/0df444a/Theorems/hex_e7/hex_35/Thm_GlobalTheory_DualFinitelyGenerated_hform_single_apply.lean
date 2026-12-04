-- Prove2me | Theorems.hex_e7.hex_35.Thm_GlobalTheory_DualFinitelyGenerated_hform_single_apply
-- name    : GlobalTheory.DualFinitelyGenerated.hform_single_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:38:51.028251+00:00
-- url     : https://prove2.me/theorems/e7354d6d-c414-5efc-b7bc-b0c7a103e0e2
-- title:
--   Dual Finitely Generated: hform single apply
-- statement:
--   The Dual Finitely Generated construction uses the hform single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HformSingleApply.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HformSingleApply.lean#L11-L13

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.DualFinitelyGenerated
variable {K : Type} [Field K] [NumberField K] [StarRing K] {d : ℕ}

theorem GlobalTheory.DualFinitelyGenerated.hform_single_apply (H : Matrix (Fin d) (Fin d) K) (i : Fin d) (x : Fin d → K) :
    Formalism.DivisionValues.hform H (Pi.single i 1) x = (H.mulVec x) i := by sorry
