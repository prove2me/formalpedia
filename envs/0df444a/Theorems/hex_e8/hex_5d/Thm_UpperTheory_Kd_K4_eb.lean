-- Prove2me | Theorems.hex_e8.hex_5d.Thm_UpperTheory_Kd_K4_eb
-- name    : UpperTheory.Kd.K4.eb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T19:03:14.336743+00:00
-- url     : https://prove2.me/theorems/e85d95b0-985d-5c3b-884b-6bd4260d6de6
-- title:
--   K4: eb
-- statement:
--   The K4 construction uses the eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/SlFixPoly.lean#L337-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/SlFixPoly.lean#L337-L519

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerPlaceAtUpperHalfPlanePointStatement
import Definitions.hex_73.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariantStatement
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjValuationSubringSameTraceStatement
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OverAffineJLineComapSlGal
import Definitions.hex_1e.hex_44.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_BddOrder
import Definitions.hex_2f.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_SlFixPoly
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_dc.hex_df.Thm_GlobalTheory_ForcedWeights_eb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
open UpperTheory.Kd.K4.EisensteinBasis

theorem UpperTheory.Kd.K4.eb :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∃ E : ℕ, 0 < E ∧ ∀ W : ValuationSubring X.K, X.OverY W → ∀ x : X.K, x ≠ 0 → ∃ y ∈ lev X ⊤, y ≠ 0 ∧ W.valuation (x ^ E / y) = 1 := by sorry
