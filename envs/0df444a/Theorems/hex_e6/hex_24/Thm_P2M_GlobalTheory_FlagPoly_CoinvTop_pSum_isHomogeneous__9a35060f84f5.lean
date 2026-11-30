-- Prove2me | Theorems.hex_e6.hex_24.Thm_P2M_GlobalTheory_FlagPoly_CoinvTop_pSum_isHomogeneous__9a35060f84f5
-- name    : P2M_GlobalTheory_FlagPoly_CoinvTop_pSum_isHomogeneous__9a35060f84f5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:28:38.518253+00:00
-- url     : https://prove2.me/theorems/e624c24b-c30f-4756-ba3a-07daa80ee361
-- title:
--   P2 M Global Theory Flag Poly Coinv Top p Sum is Homogeneous  9a35060f84f5: P2 M Global Theory Flag Poly Coinv Top p Sum is Homogeneous  9a35060f84f5
-- statement:
--   The P2 M Global Theory Flag Poly Coinv Top p Sum is Homogeneous  9a35060f84f5 construction uses the P2 M Global Theory Flag Poly Coinv Top p Sum is Homogeneous  9a35060f84f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneous.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneous.lean#L26-L29

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem P2M_GlobalTheory_FlagPoly_CoinvTop_pSum_isHomogeneous__9a35060f84f5 (τ : ι) (k : ℕ) : (pSum τ k : Pol ι N).IsHomogeneous k := by sorry

alias «GlobalTheory».«FlagPoly».«CoinvTop».«pSum_isHomogeneous'» := P2M_GlobalTheory_FlagPoly_CoinvTop_pSum_isHomogeneous__9a35060f84f5
