-- Prove2me | Theorems.hex_eb.hex_76.Thm_GlobalTheory_PsType_unipRad_points_eq
-- name    : GlobalTheory.PsType.unipRad_points_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:14.130501+00:00
-- url     : https://prove2.me/theorems/eb76f2b4-a1b5-586f-bad7-e1440e23f722
-- title:
--   Ps Type: unip Rad points eq
-- statement:
--   The Ps Type construction uses the unip Rad points eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SphericalVectorNotInBorelJacquetKernel.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SphericalVectorNotInBorelJacquetKernel.lean#L9-L16

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SphericalVectorNotInBorelJacquetKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
open GlobalTheory.DepthZeroJac GlobalTheory.IwahoriInj GlobalTheory.StepData

theorem GlobalTheory.PsType.unipRad_points_eq (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) :
    unipRad k (Equiv.sigmaUnique (Fin n) fun _ => Fin 1) = unipB k (Fin n) := by sorry
