-- Prove2me | Theorems.hex_df.hex_12.Thm_PositivityTheory_UnitaryDecomposition_DecB_formT_le
-- name    : PositivityTheory.UnitaryDecomposition.DecB.formT_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T17:37:54.623151+00:00
-- url     : https://prove2.me/theorems/df1290bc-fa36-5bf6-8cb3-0862ea3c789c
-- title:
--   Dec B: form T le
-- statement:
--   The Dec B construction uses the form T le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/ExtensionFixesSmoothVectors.lean#L52-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/CasimirDecomposition/ExtensionFixesSmoothVectors.lean#L52-L78

import Definitions.hex_a8.hex_aa.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_CasApply
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_c0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothVectorsComplexDerivedActionCayleyTransport
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_12.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirDiagonalSum
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_aa.hex_fd.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_ExtensionFixesSmoothVectors
import Theorems.hex_f9.hex_3f.Thm_GlobalTheory_T_CasimirDiagonalSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace Classical
noncomputable section
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.DecB
open CompanionTheory.Zuck PositivityTheory.UnitaryDecomposition.DecA BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (IsHCParam IsCayleyU)
open Formalism.REAL (Jm UJ)
variable {m : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem PositivityTheory.UnitaryDecomposition.DecB.formT_le (ε : Fin m → Bool) (A : Matrix (Fin m) (Fin m) ℂ) (y x : Fin m → H) :
    ‖formT ε (fun c => ∑ d, A d c • y d) (fun c => ∑ d, A d c • x d)‖ ≤
      (∑ c, (∑ d, ‖A d c‖) ^ 2) * ((∑ d, ‖x d‖) * ∑ d, ‖y d‖) := by sorry
