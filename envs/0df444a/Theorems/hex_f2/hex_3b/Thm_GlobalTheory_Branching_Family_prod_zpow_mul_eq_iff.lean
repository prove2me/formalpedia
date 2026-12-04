-- Prove2me | Theorems.hex_f2.hex_3b.Thm_GlobalTheory_Branching_Family_prod_zpow_mul_eq_iff
-- name    : GlobalTheory.Branching.Family.prod_zpow_mul_eq_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:11:06.600246+00:00
-- url     : https://prove2.me/theorems/f23b8632-c6e5-5af1-9e30-1603021ea25f
-- title:
--   Family: prod zpow mul eq iff
-- statement:
--   The Family construction uses the prod zpow mul eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EquivariantGLOfEquivariantUnitaryCoefficientSpac.lean#L109-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EquivariantGLOfEquivariantUnitaryCoefficientSpac.lean#L109-L129

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantGLOfEquivariantUnitaryCoefficientSpac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.Family
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.Branching.Family.prod_zpow_mul_eq_iff (d : ι → ℂ) (x y : ℂ) (hd : ∀ τ, d τ ≠ 0) (a b : ι → ℤ) :
    (∏ τ, d τ ^ a τ) * x = (∏ τ, d τ ^ b τ) * y ↔
      (∏ τ, d τ ^ (a τ - b τ).toNat) * x = (∏ τ, d τ ^ (b τ - a τ).toNat) * y := by sorry
