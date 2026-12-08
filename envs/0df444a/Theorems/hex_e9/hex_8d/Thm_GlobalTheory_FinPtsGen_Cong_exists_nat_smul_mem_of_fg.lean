-- Prove2me | Theorems.hex_e9.hex_8d.Thm_GlobalTheory_FinPtsGen_Cong_exists_nat_smul_mem_of_fg
-- name    : GlobalTheory.FinPtsGen.Cong.exists_nat_smul_mem_of_fg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:42:11.782208+00:00
-- url     : https://prove2.me/theorems/e98ddef4-3522-520a-8edb-1e7d6c89d29b
-- title:
--   Cong: exists nat smul mem of fg
-- statement:
--   The Cong construction uses the exists nat smul mem of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L114-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteUnitaryPointsMemOfLevelAndSplitPlace.lean#L114-L139

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_c0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralBasisOfLatticeAtPlaceStable
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryPointsMemOfLevelAndSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open scoped TensorProduct
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.FinPtsGen GlobalTheory.FinPtsGen.Cong

theorem GlobalTheory.FinPtsGen.Cong.exists_nat_smul_mem_of_fg {E : Type} [Field E] [NumberField E] {n : ℕ}
    (Λ Q : Submodule (𝓞 E) (Fin n → E)) (hspan : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) (hQ : Q.FG) :
    ∃ d : ℕ, 0 < d ∧ ∀ q ∈ Q, d • q ∈ Λ := by sorry
