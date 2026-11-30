-- Prove2me | Theorems.hex_dd.hex_b4.Thm_Formalism_L2_SG_Pf_MeasInfW_resEquiv_mul
-- name    : Formalism.L2.SG.Pf.MeasInfW.resEquiv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:34:36.522576+00:00
-- url     : https://prove2.me/theorems/ddb4fc1a-b2fd-5810-987f-593774cf5eb8
-- title:
--   Meas Inf W: res Equiv mul
-- statement:
--   The Meas Inf W construction uses the res Equiv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/MeasInfXferOf.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/MeasInfXferOf.lean#L52-L54

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

theorem Formalism.L2.SG.Pf.MeasInfW.resEquiv_mul (E : I.Ginf ≃ₜ* H) (K : Subgroup H) (x y : K.comap E.toMulEquiv.toMonoidHom) :
    resEquiv I E K (x * y) = resEquiv I E K x * resEquiv I E K y := by sorry
