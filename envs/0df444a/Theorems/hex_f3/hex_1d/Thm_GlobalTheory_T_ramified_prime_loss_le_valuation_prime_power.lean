-- Prove2me | Theorems.hex_f3.hex_1d.Thm_GlobalTheory_T_ramified_prime_loss_le_valuation_prime_power
-- name    : GlobalTheory.T.ramified_prime_loss_le_valuation_prime_power
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:20:42.18513+00:00
-- url     : https://prove2.me/theorems/f31d0ae6-9a46-5abd-b44a-0d3b193a7c72
-- title:
--   T: ramified prime loss le valuation prime power
-- statement:
--   The T construction uses the ramified prime loss le valuation prime power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/RamifiedPrimeLossLeValuationPrimePowerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/RamifiedPrimeLossLeValuationPrimePowerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RamifiedPrimeLossLeValuationPrimePower
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RamifiedPrimeLossLeValuationPrimePowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie GlobalTheory.PlaceTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ramified_prime_loss_le_valuation_prime_power : ∀ (D : D7) (K : Type) [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (j : ℕ) (w : WeightFamilies.Wt D j) (a b : ℕ), c2 D w ≤ a → Formalism.MainNotions.DIV.Cons.cHalf w ≤ b → ramLoss D la w ≤ ((vLa la ((pPow D a b b : ℕ) : K) : ℤ) : ℝ) := by sorry
