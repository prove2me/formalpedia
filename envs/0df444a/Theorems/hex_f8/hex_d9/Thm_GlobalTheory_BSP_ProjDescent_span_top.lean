-- Prove2me | Theorems.hex_f8.hex_d9.Thm_GlobalTheory_BSP_ProjDescent_span_top
-- name    : GlobalTheory.BSP.ProjDescent.span_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:55:37.820738+00:00
-- url     : https://prove2.me/theorems/f8d9cc85-b51c-56b6-9a92-2c0d8a1c91d9
-- title:
--   Proj Descent: span top
-- statement:
--   The Proj Descent construction uses the span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteProjectiveModuleElementDescentEqualizer.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteProjectiveModuleElementDescentEqualizer.lean#L15-L20

import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteProjectiveModuleElementDescentEqualizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.ProjDescent
variable {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N] {f : A →+* B} {u : M →ₛₗ[f] N}

theorem GlobalTheory.BSP.ProjDescent.span_top (h : SemiBC u) : Submodule.span B (Set.range u) = ⊤ := by sorry
