-- Prove2me | Theorems.hex_fb.hex_22.Thm_Formalism_L2_LamCM_A2_absNorm_span_real
-- name    : Formalism.L2.LamCM.A2.absNorm_span_real
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:03:30.840713+00:00
-- url     : https://prove2.me/theorems/fb223445-e775-4f52-924f-a6c5511416ad
-- title:
--   A2: abs Norm span real
-- statement:
--   The A2 construction uses the abs Norm span real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ProdMulLeDetIdeal.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ProdMulLeDetIdeal.lean#L49-L51

import Definitions.hex_7f.hex_06.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementA
import Definitions.hex_d2.hex_3d.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ProdMulLeDetIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LamCM
open NumberField IsDedekindDomain
open scoped nonZeroDivisors ComplexOrder
open Formalism.L2.LamCM.A2
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.LamCM.A2.absNorm_span_real (x : K) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) : ℚ) : ℝ) = ∏ σ : K →+* ℂ, ‖σ x‖ := by sorry
