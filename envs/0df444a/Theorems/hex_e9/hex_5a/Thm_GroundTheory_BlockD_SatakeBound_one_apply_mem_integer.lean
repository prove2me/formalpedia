-- Prove2me | Theorems.hex_e9.hex_5a.Thm_GroundTheory_BlockD_SatakeBound_one_apply_mem_integer
-- name    : GroundTheory.BlockD.SatakeBound.one_apply_mem_integer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:47:08.320257+00:00
-- url     : https://prove2.me/theorems/e95a0bbc-eca4-5b14-b73f-af2ccf0e2282
-- title:
--   Satake Bound: one apply mem integer
-- statement:
--   The Satake Bound construction uses the one apply mem integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/IdeleRoots/TorusPowers/SatakeBoundReps.lean#L88-L92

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
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GroundTheory.BlockD.SatakeBound.one_apply_mem_integer (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by sorry
