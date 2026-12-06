-- Prove2me | Theorems.hex_e0.hex_5b.Thm_GlobalTheory_BSP_KernelDescent_shape_mul
-- name    : GlobalTheory.BSP.KernelDescent.shape_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:01:14.834477+00:00
-- url     : https://prove2.me/theorems/e05b4962-c8fe-5b82-90a8-c7a8484901c3
-- title:
--   Kernel Descent: shape mul
-- statement:
--   The Kernel Descent construction uses the shape mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKernelVectorMemOEOfFrobeniusStable.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsKernelVectorMemOEOfFrobeniusStable.lean#L12-L24

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_98.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantMemReductionOfFrobeniusEquationStatement
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EchelonProjectorKernelFrobeniusStatement
import Definitions.hex_f4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKernelVectorMemOEOfFrobeniusStable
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.KernelDescent

theorem GlobalTheory.BSP.KernelDescent.shape_mul {T : Type*} [CommRing T] {d : ℕ} (I : Finset (Fin d)) (P P' : Matrix (Fin d) (Fin d) T)
    (hP : ∀ i, ∀ j ∉ I, P i j = 0) (hP' : ∀ i ∈ I, ∀ j, P' i j = if i = j then 1 else 0) : P * P' = P := by sorry
