-- Prove2me | Theorems.hex_f8.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ZetaFactor_proof_3090f7fff318
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ZetaFactor_proof_3090f7fff318
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:55.97948+00:00
-- url     : https://prove2.me/theorems/f8e15a8b-5891-5664-80f4-b15762eb3b95
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Zeta Factor proof 3090f7fff318: P2 M Ground Theory Heights  Heights Chowla Selberg Zeta Factor proof 3090f7fff318
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Zeta Factor proof 3090f7fff318 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Zeta Factor proof 3090f7fff318 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PZetaFactor.lean#L15-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PZetaFactor.lean#L15-L52

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
import Definitions.hex_ab.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PZetaFactor
import Theorems.hex_97.hex_f0.Thm_P2M_GroundTheory_Heights__Theta_DedekindBound_proof_53e4bf3d69ed
import Theorems.hex_4e.hex_b5.Thm_P2M_GroundTheory_Heights__Theta_EtaPeriodLatticeClass_proof_5ed92fbeca18

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ZetaFactor_proof_3090f7fff318 (S : PrimeDiscriminant K) : ZetaFactor.Statement S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«ZetaFactor».«proof» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ZetaFactor_proof_3090f7fff318
