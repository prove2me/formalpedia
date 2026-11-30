-- Prove2me | Theorems.hex_fd.hex_26.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_normMM_of_NM
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_NM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:54:15.683841+00:00
-- url     : https://prove2.me/theorems/fd2616dc-2c9d-5b29-b0ff-2c67b0ee0abe
-- title:
--   R6: norm MM of NM
-- statement:
--   The R6 construction uses the norm MM of NM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ProdAbsNormDifferentIdealPowers.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ProdAbsNormDifferentIdealPowers.lean#L140-L141

import Mathlib
import Definitions.hex_39.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LinearIndependentOfDetGram
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero
import Definitions.hex_36.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FinrankOFOE
import Definitions.hex_02.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FieldDictionaryHolds
import Definitions.hex_ad.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramDeterminantFormula
import Definitions.hex_16.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersEqInv
import Definitions.hex_1e.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ProdAbsNormDifferentIdealPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical ValuativeRel
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_NM (hN : NMPseudo) : NormMM := by sorry
