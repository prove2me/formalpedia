-- Prove2me | Theorems.hex_de.hex_36.Thm_GlobalTheory_EisShift_taylor_coeff_pred
-- name    : GlobalTheory.EisShift.taylor_coeff_pred
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:54:45.599212+00:00
-- url     : https://prove2.me/theorems/de363c4d-a31e-5f7a-84af-fd5ca956077b
-- title:
--   Eis Shift: taylor coeff pred
-- statement:
--   The Eis Shift construction uses the taylor coeff pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniformiserEisensteinNotInXPow.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniformiserEisensteinNotInXPow.lean#L10-L23

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMinpolyUniformizerWittTotallyRamifiedStatement
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserEisensteinNotInXPow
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
open GlobalTheory GlobalTheory.EisShift

theorem GlobalTheory.EisShift.taylor_coeff_pred {R : Type*} [CommRing R] (f : Polynomial R) (hf : f.Monic) (n : ℕ)
    (hn : f.natDegree = n + 1) (r : R) :
    (Polynomial.taylor r f).coeff n = f.coeff n + ((n + 1 : ℕ) : R) * r := by sorry
