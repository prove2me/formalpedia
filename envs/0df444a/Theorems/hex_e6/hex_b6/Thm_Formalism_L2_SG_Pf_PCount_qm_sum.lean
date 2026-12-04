-- Prove2me | Theorems.hex_e6.hex_b6.Thm_Formalism_L2_SG_Pf_PCount_qm_sum
-- name    : Formalism.L2.SG.Pf.PCount.qm_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:49:39.113769+00:00
-- url     : https://prove2.me/theorems/e6b61cef-f792-52fa-aa37-e867d7659d0e
-- title:
--   PCount: qm sum
-- statement:
--   The PCount construction uses the qm sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefXiTyped.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefXiTyped.lean#L37-L38

import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Definitions.hex_af.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefLoc
import Definitions.hex_31.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGCong
import Definitions.hex_4e.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefXiTyped
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [ValuativeRel K] (q : K)

theorem Formalism.L2.SG.Pf.PCount.qm_sum {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, QM q (f i)) : QM q (∑ i ∈ s, f i) := by sorry
