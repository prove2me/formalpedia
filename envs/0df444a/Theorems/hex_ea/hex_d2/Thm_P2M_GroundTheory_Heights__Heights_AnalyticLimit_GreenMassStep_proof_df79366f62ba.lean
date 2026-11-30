-- Prove2me | Theorems.hex_ea.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_proof_df79366f62ba
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_proof_df79366f62ba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:25:06.276577+00:00
-- url     : https://prove2.me/theorems/ead2c8e1-d54c-5802-afa4-e42cfac34049
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Step proof df79366f62ba: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Step proof df79366f62ba
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Step proof df79366f62ba construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Step proof df79366f62ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStep.lean#L17-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStep.lean#L17-L99

import Mathlib
import Definitions.hex_cf.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassStep
import Definitions.hex_e9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepA
import Definitions.hex_80.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepB
import Definitions.hex_f2.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStep
import Theorems.hex_dd.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_proof_a673b9071a38
import Theorems.hex_f2.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassZero_proof_49a86321ab0c
import Theorems.hex_6f.hex_18.Thm_ReciprocityTheory_AnForm_M_byPartsSymm
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_45.hex_f3.Thm_ReciprocityTheory_AnForm_M_poincareLelong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh MIntegrable mInt logNormSec
  isPotential_ofFun mIntSymm mIntAdd mIntRsmul mIntLinear mIntNonneg mIntegrableCont
  logNormIntegrable poincareLelong byPartsSymm isPotentialRsmul)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_proof_df79366f62ba : GreenMassStep.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassStep».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_proof_df79366f62ba
