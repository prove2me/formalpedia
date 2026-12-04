-- Prove2me | Theorems.hex_dd.hex_48.Thm_P2M_GlobalTheory_OmPhiInt_intOff_zpow__5cbcdd8dd35a
-- name    : P2M_GlobalTheory_OmPhiInt_intOff_zpow__5cbcdd8dd35a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:35:04.288531+00:00
-- url     : https://prove2.me/theorems/dd483cd3-f0d5-5695-a290-5e857ff4da8d
-- title:
--   P2 M Global Theory Om Phi Int int Off zpow  5cbcdd8dd35a: P2 M Global Theory Om Phi Int int Off zpow  5cbcdd8dd35a
-- statement:
--   The P2 M Global Theory Om Phi Int int Off zpow  5cbcdd8dd35a construction uses the P2 M Global Theory Om Phi Int int Off zpow  5cbcdd8dd35a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralAwayFromMovedLocalDatum.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralAwayFromMovedLocalDatum.lean#L20-L22

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_4b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoprimeMulIsIntegral
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAwayFromMovedLocalDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.OmPhiInt
variable {S : Finset ℕ}

theorem P2M_GlobalTheory_OmPhiInt_intOff_zpow__5cbcdd8dd35a {z : ℂ} (h : IntOff S z) (h' : IntOff S z⁻¹) : ∀ n : ℤ, IntOff S (z ^ n)
  := by sorry

alias «GlobalTheory».«OmPhiInt».«intOff_zpow'» := P2M_GlobalTheory_OmPhiInt_intOff_zpow__5cbcdd8dd35a
