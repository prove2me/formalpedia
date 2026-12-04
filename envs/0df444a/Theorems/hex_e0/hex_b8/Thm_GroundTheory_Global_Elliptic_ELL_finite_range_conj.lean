-- Prove2me | Theorems.hex_e0.hex_b8.Thm_GroundTheory_Global_Elliptic_ELL_finite_range_conj
-- name    : GroundTheory.Global.Elliptic.ELL.finite_range_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:10.971757+00:00
-- url     : https://prove2.me/theorems/e0b814d7-ff27-5513-a3e6-810066610df1
-- title:
--   ELL: finite range conj
-- statement:
--   The ELL construction uses the finite range conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Algebraicity.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Algebraicity.lean#L85-L90

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K]
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.ELL.finite_range_conj (x : ELL K) :
    (Set.range fun σ : ℂ ≃+* ℂ ↦ σ (ELL.j x)).Finite := by sorry
