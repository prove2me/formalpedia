-- Prove2me | Theorems.hex_ec.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_H0_eq_ker_frobenius_sub_one_524cd97fc765
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_H0_eq_ker_frobenius_sub_one_524cd97fc765
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:24.035347+00:00
-- url     : https://prove2.me/theorems/eccd0e5c-c160-5f84-bf75-84dad0860b8a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth H0 eq ker frobenius sub one 524cd97fc765: P2 M Global Theory Companion Theory Hypotheses  Unr Orth H0 eq ker frobenius sub one 524cd97fc765
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth H0 eq ker frobenius sub one 524cd97fc765 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth H0 eq ker frobenius sub one 524cd97fc765 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L238-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L238-L267

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D} {rho : Representation R D M}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_H0_eq_ker_frobenius_sub_one_524cd97fc765 (hc : ContAction rho) (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hI : ∀ σ ∈ I, rho σ = 1) : H0 rho = LinearMap.ker (rho φ - 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«H0_eq_ker_frobenius_sub_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_H0_eq_ker_frobenius_sub_one_524cd97fc765
