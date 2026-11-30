-- Prove2me | Theorems.hex_f6.hex_25.Thm_Formalism_L2_SG_Pf_RowForm_ClassFramePositivePartDecomposition_ylift_rev
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition.ylift_rev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:39:48.503786+00:00
-- url     : https://prove2.me/theorems/f625b69e-ddc9-53fd-90c0-968ddea9ddd5
-- title:
--   Class Frame Positive Part Decomposition: ylift rev
-- statement:
--   The Class Frame Positive Part Decomposition construction uses the ylift rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/SecondNormalTransport.lean#L114-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/SecondNormalTransport.lean#L114-L130

import Mathlib
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_e6.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_SecondNormalTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'}
  {β : S.V ≃ₗ[E] S.V}

theorem Formalism.L2.SG.Pf.RowForm.ClassFramePositivePartDecomposition.ylift_rev (hTh : Th Λ F F' F'' β = Hp Λ F F') {y : S.V} (hy : y ∈ Ylift Λ F F'') : y ∈ UUE Λ F F' := by sorry
