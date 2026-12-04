-- Prove2me | Theorems.hex_ee.hex_d3.Thm_Formalism_FourierDecayAlt_P_PBL_psd_congr
-- name    : Formalism.FourierDecayAlt.P.PBL.psd_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:55:47.034286+00:00
-- url     : https://prove2.me/theorems/eed3843c-29af-5a23-893e-242c69cfd1f8
-- title:
--   PBL: psd congr
-- statement:
--   The PBL construction uses the psd congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L196-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L196-L201

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Theorems.hex_af.hex_0d.Thm_Formalism_FourierDecayAlt_P_DensitySumsAndDomination_psd_congr
import Theorems.hex_ad.hex_df.Thm_Formalism_FourierDecayAlt_P_FiniteClassesPositiveSums_psd_congr
import Theorems.hex_23.hex_1a.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_psd_congr
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Jx7_psd_congr
import Theorems.hex_71.hex_f1.Thm_Formalism_FourierDecayAlt_P_Jx8_psd_congr
import Theorems.hex_85.hex_77.Thm_Formalism_FourierDecayAlt_P_Jx9_psd_congr
import Theorems.hex_e8.hex_ab.Thm_Formalism_FourierDecayAlt_P_MeanPositiveSemidefinite_psd_congr
import Theorems.hex_e6.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBB_psd_congr
import Theorems.hex_f6.hex_a8.Thm_Formalism_FourierDecayAlt_P_PositiveSemidefiniteClosure_psd_congr
import Theorems.hex_ca.hex_d2.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_A1_psd_congr
import Theorems.hex_af.hex_a6.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_B1_psd_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBL.psd_congr {α : Type} {Y : Finset α} {k k' : α → α → ℂ} (h : ∀ x ∈ Y, ∀ y ∈ Y, k x y = k' x y)
    (hk : TB.PSDOn Y k) : TB.PSDOn Y k' := by sorry
