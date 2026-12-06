-- Prove2me | Theorems.hex_f8.hex_89.Thm_GlobalTheory_Mem_KPsiRam_prime_dvd_discr_iSup_kPsi
-- name    : GlobalTheory.Mem.KPsiRam.prime_dvd_discr_iSup_kPsi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:41:48.297929+00:00
-- url     : https://prove2.me/theorems/f88961cd-15b6-5844-bcdf-ff6dcac4c679
-- title:
--   KPsi Ram: prime dvd discr i Sup k Psi
-- statement:
--   The KPsi Ram construction uses the prime dvd discr i Sup k Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeDvdOfMemDifferent.lean#L85-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimeDvdOfMemDifferent.lean#L85-L122

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_ea.hex_66.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRoot
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_0e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeDvdOfMemDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.FieldsEx
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KPsiRam

theorem GlobalTheory.Mem.KPsiRam.prime_dvd_discr_iSup_kPsi : ∀ (P : Pre) (δ : FieldDat P),
    ∃ _ : NumberField ↥(⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j), ∀ p : ℕ, p.Prime →
      p ∣ (discr ↥(⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j)).natAbs → p ∣ classNumber P.host.E * (discr P.host.E).natAbs := by sorry
