-- Prove2me | Theorems.hex_fc.hex_f6.Thm_PI_UnitaryGroupMassFormula_CntFormula_skE_mem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.skE_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:56:01.93489+00:00
-- url     : https://prove2.me/theorems/fcf646a2-370d-5b8a-a189-df0660ded5f5
-- title:
--   Cnt Formula: sk E mem
-- statement:
--   The Cnt Formula construction uses the sk E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DsumCancel.lean#L120-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DsumCancel.lean#L120-L161

import Mathlib
import Definitions.hex_35.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichLApply
import Definitions.hex_a4.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DsumCancel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.skE_mem (D : Formalism.BasicNotions.D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hF : FixedOK D F0 Λ) (S : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E)
    (hS : ∀ i j, star (S j i) = -S i j)
    (hO : ∀ i j, ∃ o : 𝓞 D.host.E, algebraMap (𝓞 D.host.E) D.host.E o = S i j) :
    skE D S ∈ N0 F0 Λ := by sorry
