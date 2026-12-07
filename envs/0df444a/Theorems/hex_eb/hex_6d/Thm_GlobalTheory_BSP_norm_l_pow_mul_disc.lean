-- Prove2me | Theorems.hex_eb.hex_6d.Thm_GlobalTheory_BSP_norm_l_pow_mul_disc
-- name    : GlobalTheory.BSP.norm_l_pow_mul_disc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:38:31.062328+00:00
-- url     : https://prove2.me/theorems/eb6d5681-41ae-5c0f-aa90-0c021b90b9c5
-- title:
--   BSP: norm l pow mul disc
-- statement:
--   The BSP construction uses the norm l pow mul disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedOfPhiEquationDisc.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBoundedOfPhiEquationDisc.lean#L37-L41

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_01.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBaseEqOfClosedDiscExtendsNormLeOneStatement
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFactsStatement
import Definitions.hex_95.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsClosedDiscExtensionOfPowDvdStatement
import Definitions.hex_5f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPhiContractionDiscStepStatement
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedOfPhiEquationDisc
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.norm_l_pow_mul_disc (l : ℕ) [Fact l.Prime] {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0) (k : ℕ)
    (y : Disc l u ρ) : ‖((l : ℕ) : Disc l u ρ) ^ k * y‖ = ‖y‖ / (l : ℝ) ^ k := by sorry
