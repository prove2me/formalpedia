-- Prove2me | Theorems.hex_eb.hex_22.Thm_GlobalTheory_EpsilonAssociated_isEps_bk
-- name    : GlobalTheory.EpsilonAssociated.isEps_bk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:02.213853+00:00
-- url     : https://prove2.me/theorems/eb222e7f-f3cd-5a23-98a6-6d1520d35501
-- title:
--   Epsilon Associated: is Eps bk
-- statement:
--   The Epsilon Associated construction uses the is Eps bk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerTiltMinusOneAssociated.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerTiltMinusOneAssociated.lean#L9-L10

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerSubOneAinfPropertiesCompatibleRoots
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerTiltMinusOneAssociated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.EpsilonAssociated

theorem GlobalTheory.EpsilonAssociated.isEps_bk {l : ℕ} [Fact l.Prime] {e : OCb l} (h : IsEps e) : GlobalTheory.BKGal.IsEps e := by sorry
