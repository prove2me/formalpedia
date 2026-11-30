-- Prove2me | Theorems.hex_f6.hex_ba.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_sameBlock_iff
-- name    : Formalism.MainNotions.LocalOrbitGerms.Cls.sameBlock_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:01:14.311754+00:00
-- url     : https://prove2.me/theorems/f6ba27e8-f091-4354-a3f4-8b452a83cc09
-- title:
--   Cls: same Block iff
-- statement:
--   The Cls construction uses the same Block iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L1182-L1202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalOrbitGerms.lean#L1182-L1202

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexConjugate
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Cls
variable {E : Type} [CommRing E]

theorem Formalism.MainNotions.LocalOrbitGerms.Cls.sameBlock_iff : ∀ (bs : List (Eˣ × ℕ+)) (a b : ℕ), a < (bs.map (fun b => (b.2 : ℕ))).sum →
    b < (bs.map (fun b => (b.2 : ℕ))).sum →
    (sameBlock bs a b = true ↔ blk (bs.map (fun b => (b.2 : ℕ))) a = blk (bs.map (fun b => (b.2 : ℕ))) b)
  := by sorry
