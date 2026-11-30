-- Prove2me | Theorems.hex_de.hex_58.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_Ident_prod_conj
-- name    : GlobalTheory.CompanionTheory.RealCount.Tope.Ident.prod_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:04:55.230025+00:00
-- url     : https://prove2.me/theorems/de583933-9047-5266-8386-783dbc2c6bfe
-- title:
--   Ident: prod conj
-- statement:
--   The Ident construction uses the prod conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L210-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightPolynomialTraceIdentity.lean#L210-L214

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope GlobalTheory.CompanionTheory.RealCount.Tope.Ident
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.Tope.Ident.prod_conj (z : Fin n → ℂˣ) (hz : ∀ a, ‖(z a : ℂ)‖ = 1) :
    ∏ a, ∏ b, (1 + conj (z a : ℂ) / conj (z b : ℂ)) = ∏ a, ∏ b, (1 + (z a : ℂ) / z b) := by sorry
