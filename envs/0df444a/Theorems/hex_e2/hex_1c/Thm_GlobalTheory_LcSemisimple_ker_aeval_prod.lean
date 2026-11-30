-- Prove2me | Theorems.hex_e2.hex_1c.Thm_GlobalTheory_LcSemisimple_ker_aeval_prod
-- name    : GlobalTheory.LcSemisimple.ker_aeval_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:48:21.735799+00:00
-- url     : https://prove2.me/theorems/e21c8c53-9d83-5cdc-b090-e862ff7f62c3
-- title:
--   Lc Semisimple: ker aeval prod
-- statement:
--   The Lc Semisimple construction uses the ker aeval prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameDescentConnectionSemisimpleEigenvalues.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameDescentConnectionSemisimpleEigenvalues.lean#L75-L87

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGradedStatement
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAddStatement
import Definitions.hex_42.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvalues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcSemisimple

theorem GlobalTheory.LcSemisimple.ker_aeval_prod {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (v : ℤ → K) (hv : Function.Injective v) (s : Finset ℤ) :
    LinearMap.ker (Polynomial.aeval f (∏ i ∈ s, (Polynomial.X - Polynomial.C (v i)))) = ⨆ i ∈ s, f.eigenspace (v i) := by sorry
