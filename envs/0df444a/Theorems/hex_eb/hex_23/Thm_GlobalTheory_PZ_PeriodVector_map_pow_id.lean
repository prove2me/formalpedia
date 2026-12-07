-- Prove2me | Theorems.hex_eb.hex_23.Thm_GlobalTheory_PZ_PeriodVector_map_pow_id
-- name    : GlobalTheory.PZ.PeriodVector.map_pow_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:28.912899+00:00
-- url     : https://prove2.me/theorems/eb236617-a04b-522c-b590-3a81b96cc7f7
-- title:
--   Period Vector: map pow id
-- statement:
--   The Period Vector construction uses the map pow id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L314-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L314-L319

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {F K B : Type} [Field F] [Field K] [CommRing B] [Algebra F K] [Algebra F B]

theorem GlobalTheory.PZ.PeriodVector.map_pow_id {V : Type} [AddCommGroup V] [Module K V] [Module F V] [IsScalarTower F K V] (s : B →ₐ[F] B)
    (n : ℕ) : (AlgebraTensorModule.map (LinearMap.id : V →ₗ[K] V) s.toLinearMap : V ⊗[F] B →ₗ[K] V ⊗[F] B) ^ n =
      AlgebraTensorModule.map (LinearMap.id : V →ₗ[K] V) (s ^ n).toLinearMap := by sorry
