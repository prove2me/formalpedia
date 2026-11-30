-- Prove2me | Theorems.hex_e6.hex_59.Thm_UpperTheory_valuation_siegelUnitLevel_eq_one
-- name    : UpperTheory.valuation_siegelUnitLevel_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:59:55.56687+00:00
-- url     : https://prove2.me/theorems/e659fa98-5ae0-52bc-bdcd-e1f4c3581815
-- title:
--   Upper Theory: valuation siegel Unit Level eq one
-- statement:
--   The Upper Theory construction uses the valuation siegel Unit Level eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/ValuationSiegelUnitLevelEqOne.lean#L181-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/ValuationSiegelUnitLevelEqOne.lean#L181-L184

import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralModularTowerJCompGlTwoPosRat
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_1d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OverAffineJLineComapSlGalStatement
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Mathlib
import Definitions.hex_29.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_ValuationSiegelUnitLevelEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Glue

theorem UpperTheory.valuation_siegelUnitLevel_eq_one :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (c N D : ℕ) (a : ℤ × ℤ), 1 < c → Nat.Coprime c 6 → Nat.Coprime c D → 0 < N → 0 < D → ¬ ((D : ℤ) ∣ a.1 ∧ (D : ℤ) ∣ a.2) → ∀ W : ValuationSubring X.K, X.OverY W → W.valuation (sgN X c N D a) = 1 := by sorry
