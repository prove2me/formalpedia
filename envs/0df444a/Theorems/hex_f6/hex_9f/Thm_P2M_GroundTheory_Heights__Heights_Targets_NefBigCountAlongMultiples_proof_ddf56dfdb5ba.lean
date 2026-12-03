-- Prove2me | Theorems.hex_f6.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_proof_ddf56dfdb5ba
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_proof_ddf56dfdb5ba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T02:25:41.401394+00:00
-- url     : https://prove2.me/theorems/f69f5d69-2664-5da9-868c-0c269a0b04be
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples proof ddf56dfdb5ba: P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples proof ddf56dfdb5ba
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples proof ddf56dfdb5ba construction uses the P2 M Ground Theory Heights  Heights Targets Nef Big Count Along Multiples proof ddf56dfdb5ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefBigCountAlongMultiples.lean#L73-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefBigCountAlongMultiples.lean#L73-L111

import Mathlib
import Definitions.hex_e4.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsNefBigCountAlongMultiples
import Definitions.hex_a8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiplesAmple
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Definitions.hex_9d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleGeneric
import Definitions.hex_ca.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefBigCountAlongMultiples
import Theorems.hex_7f.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_proof_52cf28916897
import Theorems.hex_5f.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_proof_a5e476ddade5
import Theorems.hex_b9.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G4_proof_45e4e3e1c269
import Theorems.hex_fd.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G6_proof_f55be4f8a177
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_af.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_proof_c27cf8bcbcd1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefBigCountAlongMultiples

theorem P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_proof_ddf56dfdb5ba (hG2 : G2.Statement) (hAC : AmpleCountAlongMultiples.StatementAmple)
    (hNA : NefAmpleGeneric.Statement) (hGD : GenDegGeomDeg.Statement) (hPk : PackingStatement) :
    NefBigCountAlongMultiples.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefBigCountAlongMultiples».«proof» := P2M_GroundTheory_Heights__Heights_Targets_NefBigCountAlongMultiples_proof_ddf56dfdb5ba
