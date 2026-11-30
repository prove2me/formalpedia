-- Prove2me | Theorems.hex_ef.hex_b0.Thm_P2M_PI_CntNotIntW_resChar_mem__44359b81ee46
-- name    : P2M_PI_CntNotIntW_resChar_mem__44359b81ee46
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:00.908165+00:00
-- url     : https://prove2.me/theorems/efb0eb0f-aae6-54b7-8806-07413302b6b6
-- title:
--   P2 M PI Cnt Not Int W res Char mem  44359b81ee46: P2 M PI Cnt Not Int W res Char mem  44359b81ee46
-- statement:
--   The P2 M PI Cnt Not Int W res Char mem  44359b81ee46 construction uses the P2 M PI Cnt Not Int W res Char mem  44359b81ee46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseAlgebraMap.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseAlgebraMap.lean#L24-L28

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_PI_CntNotIntW_resChar_mem__44359b81ee46 (D : Formalism.BasicNotions.D7) (p : PlF D) : ((Loc.resChar p : ℕ) : 𝓞 D.host.F) ∈ p.asIdeal := by sorry

alias «PI».«CntNotIntW».«resChar_mem'» := P2M_PI_CntNotIntW_resChar_mem__44359b81ee46
