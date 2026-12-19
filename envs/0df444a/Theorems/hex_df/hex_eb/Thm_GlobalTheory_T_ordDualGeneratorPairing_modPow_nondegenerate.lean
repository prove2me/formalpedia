-- Prove2me | Theorems.hex_df.hex_eb.Thm_GlobalTheory_T_ordDualGeneratorPairing_modPow_nondegenerate
-- name    : GlobalTheory.T.ordDualGeneratorPairing_modPow_nondegenerate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T17:04:15.6563+00:00
-- url     : https://prove2.me/theorems/dfebb6a5-57e6-56ae-91b4-cace2728b5da
-- title:
--   T: ord Dual Generator Pairing mod Pow nondegenerate
-- statement:
--   The T construction uses the ord Dual Generator Pairing mod Pow nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdDualGeneratorPairingModPowNondegenerateStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdDualGeneratorPairingModPowNondegenerateStatement.lean#L8-L9

import Definitions.hex_c3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdDualGeneratorPairingModPowNondegenerate
import Mathlib
import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdDualGeneratorPairingModPowNondegenerateStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix

theorem GlobalTheory.T.ordDualGeneratorPairing_modPow_nondegenerate : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (n : ℕ) (b : Qn c n), (∀ a : Qn c n, GlobalTheory.Ord2.SelPerp.tbA c n (a * b) = 0) → b = 0 := by sorry
