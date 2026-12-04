-- Prove2me | Theorems.hex_ea.hex_eb.Thm_Formalism_L2_KerInert_PullbackComparison_gens_push
-- name    : Formalism.L2.KerInert.PullbackComparison.gens_push
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:47:01.089071+00:00
-- url     : https://prove2.me/theorems/eaeb52b8-d2c9-502c-9c0a-c45f8fe41c05
-- title:
--   Pullback Comparison: gens push
-- statement:
--   The Pullback Comparison construction uses the gens push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L537-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntPull.lean#L537-L546

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.KerInert.PullbackComparison.gens_push {N N' : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h2 : star γ * γ = 1) (M : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (A : Matrix (Fin N') (Fin N) D.host.E)
    (hA : ∀ y ∈ M, A.mulVec y ∈ M') :
    ∀ x ∈ SDLat.smulLat γ M, (γ' * A * star γ).mulVec x ∈ SDLat.smulLat γ' M' := by sorry
