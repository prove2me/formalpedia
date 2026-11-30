-- Prove2me | Theorems.hex_e5.hex_f2.Thm_P2M_GlobalTheory_MomOne_SmallTors_norm_zc__953d02924cca
-- name    : P2M_GlobalTheory_MomOne_SmallTors_norm_zc__953d02924cca
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:04:41.78561+00:00
-- url     : https://prove2.me/theorems/e5f2f058-80fc-536c-b1de-3ceaf860a2c2
-- title:
--   P2 M Global Theory Mom One Small Tors norm zc  953d02924cca: P2 M Global Theory Mom One Small Tors norm zc  953d02924cca
-- statement:
--   The P2 M Global Theory Mom One Small Tors norm zc  953d02924cca construction uses the P2 M Global Theory Mom One Small Tors norm zc  953d02924cca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallTorsionKilledByPrimePowers.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallTorsionKilledByPrimePowers.lean#L14-L17

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTors
variable {q : ℕ} [hq : Fact q.Prime]

theorem P2M_GlobalTheory_MomOne_SmallTors_norm_zc__953d02924cca (a : ℤ_[q]) : ‖zc a‖ = ‖a‖ := by sorry

alias «GlobalTheory».«MomOne».«SmallTors».«norm_zc'» := P2M_GlobalTheory_MomOne_SmallTors_norm_zc__953d02924cca
