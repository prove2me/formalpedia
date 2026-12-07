-- Prove2me | Theorems.hex_ef.hex_20.Thm_GlobalTheory_PZ_PeriodVector_exists_eps
-- name    : GlobalTheory.PZ.PeriodVector.exists_eps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:48:03.848248+00:00
-- url     : https://prove2.me/theorems/ef20ddf7-e914-5e10-a5b6-67b27d3c1020
-- title:
--   Period Vector: exists eps
-- statement:
--   The Period Vector construction uses the exists eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L26-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L26-L60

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1d.hex_4f.Thm_GlobalTheory_MemLoc_PdModP_exists_eps
import Theorems.hex_73.hex_0f.Thm_GlobalTheory_MemLoc_PhiInj_exists_eps
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps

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
variable {F E K B : Type} [Field F] [Field E] [Field K] [CommRing B] [Algebra F E] [Algebra F K] [Algebra E K]
  [IsScalarTower F E K] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
variable (F E K B)

theorem GlobalTheory.PZ.PeriodVector.exists_eps [FiniteDimensional F E] [CharZero F] : ∃ ε : K ⊗[F] B,
    (∀ c : E, (algebraMap E K c ⊗ₜ[F] (1 : B)) * ε = ((1 : K) ⊗ₜ[F] algebraMap E B c) * ε) ∧
    (∀ s : B →ₐ[F] B, (∀ c, s (algebraMap E B c) = algebraMap E B c) →
      Algebra.TensorProduct.map (AlgHom.id F K) s ε = ε) ∧
    ∀ (ι : Type) [Fintype ι] (b : Module.Basis ι E K) (a : ι → B),
      ε * ∑ i, b i ⊗ₜ[F] a i = 0 → ∀ i, a i = 0 := by sorry
