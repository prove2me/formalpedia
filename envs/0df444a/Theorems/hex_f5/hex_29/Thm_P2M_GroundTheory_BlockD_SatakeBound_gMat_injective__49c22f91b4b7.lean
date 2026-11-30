-- Prove2me | Theorems.hex_f5.hex_29.Thm_P2M_GroundTheory_BlockD_SatakeBound_gMat_injective__49c22f91b4b7
-- name    : P2M_GroundTheory_BlockD_SatakeBound_gMat_injective__49c22f91b4b7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:47:09.558573+00:00
-- url     : https://prove2.me/theorems/f5293478-710d-59be-ad61-3213368fe364
-- title:
--   P2 M Ground Theory Block D Satake Bound g Mat injective  49c22f91b4b7: P2 M Ground Theory Block D Satake Bound g Mat injective  49c22f91b4b7
-- statement:
--   The P2 M Ground Theory Block D Satake Bound g Mat injective  49c22f91b4b7 construction uses the P2 M Ground Theory Block D Satake Bound g Mat injective  49c22f91b4b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L125-L126

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GLnLocal Iwasawa Finset Matrix
open scoped ValuativeRel
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem P2M_GroundTheory_BlockD_SatakeBound_gMat_injective__49c22f91b4b7 (S : Finset (Fin n)) : Function.Injective (gMat (F := F) S) := by sorry

alias «GroundTheory».«BlockD».«SatakeBound».«gMat_injective'» := P2M_GroundTheory_BlockD_SatakeBound_gMat_injective__49c22f91b4b7
