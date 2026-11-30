-- Prove2me | Theorems.hex_fa.hex_75.Thm_P2M_GlobalTheory_Mem_Top_large__lgOn_517b5359a1d4
-- name    : P2M_GlobalTheory_Mem_Top_large__lgOn_517b5359a1d4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:08.946877+00:00
-- url     : https://prove2.me/theorems/fa7594fc-5eb3-5bf4-95e7-02f17e9d1b5a
-- title:
--   P2 M Global Theory Mem Top large  lg On 517b5359a1d4: P2 M Global Theory Mem Top large  lg On 517b5359a1d4
-- statement:
--   The P2 M Global Theory Mem Top large  lg On 517b5359a1d4 construction uses the P2 M Global Theory Mem Top large  lg On 517b5359a1d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CmQuadraticFormEqAlternatingForm.lean#L268-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CmQuadraticFormEqAlternatingForm.lean#L268-L271

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable {Δ : Pre → Type} {Sm : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Prop} {K : Ctx}

theorem P2M_GlobalTheory_Mem_Top_large__lgOn_517b5359a1d4 {p : ∀ B : Base, Fr B.toPre → TwDat B → Prop} (hp : large₂ K p) : LgOn Sm K fun B f _ T => p B f T := by sorry

alias «GlobalTheory».«Mem».«Top».«large₂».«lgOn» := P2M_GlobalTheory_Mem_Top_large__lgOn_517b5359a1d4
