-- Prove2me | Theorems.hex_f7.hex_d9.Thm_GroundTheory_Global_Elliptic_exists_polynomial_mul_analyticAt_off_lattice
-- name    : GroundTheory.Global.Elliptic.exists_polynomial_mul_analyticAt_off_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:38:46.550857+00:00
-- url     : https://prove2.me/theorems/f7d91a34-e610-4746-abbb-d49ddbefb1f7
-- title:
--   Elliptic: exists polynomial mul analytic At off lattice
-- statement:
--   The Elliptic construction uses the exists polynomial mul analytic At off lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/EllipticRational.lean#L178-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/EllipticRational.lean#L178-L230

import Mathlib
import Definitions.hex_7b.hex_fa.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticFunctions
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set Polynomial
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L : PeriodPair}

theorem GroundTheory.Global.Elliptic.exists_polynomial_mul_analyticAt_off_lattice {f : ℂ → ℂ} (hf : Meromorphic f)
    (hp : IsPeriodic L f) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ z ∉ L.lattice, AnalyticAt ℂ (fun w ↦ Q.eval (℘[L] w) * f w) z := by sorry
