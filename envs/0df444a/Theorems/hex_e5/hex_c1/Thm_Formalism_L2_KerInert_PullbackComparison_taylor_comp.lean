-- Prove2me | Theorems.hex_e5.hex_c1.Thm_Formalism_L2_KerInert_PullbackComparison_taylor_comp
-- name    : Formalism.L2.KerInert.PullbackComparison.taylor_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:47:47.170316+00:00
-- url     : https://prove2.me/theorems/e5c12bc8-e50a-52e3-9700-8e982402a575
-- title:
--   Pullback Comparison: taylor comp
-- statement:
--   The Pullback Comparison construction uses the taylor comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L177-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L177-L190

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}

theorem Formalism.L2.KerInert.PullbackComparison.taylor_comp (H : VC D N N' → ℂ) (hH : AnalyticOnNhd ℂ H Set.univ)
    (A : VC D N N' →L[ℂ] VC D N N') (α : Mono D N N') :
    taylor D (H ∘ A) α = ∑ β ∈ Finset.finsuppAntidiag Finset.univ (α.sum fun _ m => m),
      taylor D H β * coeff α (β.prod fun s e => (∑ k, cz D (A (coordV D k)) s • X k) ^ e) := by sorry
