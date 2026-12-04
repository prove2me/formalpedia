-- Prove2me | Theorems.hex_e1.hex_f0.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_tri
-- name    : Formalism.L2.SG.Pf.IdBlocks2.Conj.tri
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:43:00.452234+00:00
-- url     : https://prove2.me/theorems/e1f0f99a-6bf4-576a-a373-6aff55be03d3
-- title:
--   Conj: tri
-- statement:
--   The Conj construction uses the tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L225-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L225-L258

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.IdBlocks2.Conj.tri (G : Fin D.R.rS → (VS D).V) (a : ℕ) (h : ∀ c : Fin D.R.rS, c.1 < a → G c - X.eX c ∈ Xl X c.1) :
    Submodule.span D.host.E (G '' {c | c.1 < a}) = Xl X a := by sorry
