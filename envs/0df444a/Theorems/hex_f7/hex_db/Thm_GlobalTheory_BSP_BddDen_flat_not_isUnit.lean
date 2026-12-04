-- Prove2me | Theorems.hex_f7.hex_db.Thm_GlobalTheory_BSP_BddDen_flat_not_isUnit
-- name    : GlobalTheory.BSP.BddDen.flat_not_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:13:07.734587+00:00
-- url     : https://prove2.me/theorems/f7db2fdf-8381-5e1f-a922-1f3289182fde
-- title:
--   Bdd Den: flat not is Unit
-- statement:
--   The Bdd Den construction uses the flat not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfUnitBoundedTeichmullerFlatDenominators.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfUnitBoundedTeichmullerFlatDenominators.lean#L34-L43

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneSurjectiveWittTilt
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfUnitBoundedTeichmullerFlatDenominators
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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.BddDen
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.BSP.BddDen.flat_not_isUnit {K : FinExt l} (bk : BK K) : ¬ IsUnit bk.flat := by sorry
