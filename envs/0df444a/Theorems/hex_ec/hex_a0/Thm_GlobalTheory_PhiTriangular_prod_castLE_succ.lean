-- Prove2me | Theorems.hex_ec.hex_a0.Thm_GlobalTheory_PhiTriangular_prod_castLE_succ
-- name    : GlobalTheory.PhiTriangular.prod_castLE_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:13.64027+00:00
-- url     : https://prove2.me/theorems/eca04b13-941b-5670-9d16-648d3557af18
-- title:
--   Phi Triangular: prod cast LE succ
-- statement:
--   The Phi Triangular construction uses the prod cast LE succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdPartialZpow.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdPartialZpow.lean#L27-L36

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_3e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFinEqSumCastLEOfVanish
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S GlobalTheory.Dec
open GlobalTheory GlobalTheory.PhiTriangular

theorem GlobalTheory.PhiTriangular.prod_castLE_succ {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    ∏ j : Fin (i.val + 1), d (Fin.castLE i.isLt j) = ∏ l : Fin n, if l ≤ i then d l else 1 := by sorry
