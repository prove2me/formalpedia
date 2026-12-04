-- Prove2me | Theorems.hex_e5.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_deg_gen_658e057ca98c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_deg_gen_658e057ca98c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:58.781021+00:00
-- url     : https://prove2.me/theorems/e5810d71-1cec-5aae-ae51-8b4b238e7f67
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo deg gen 658e057ca98c: P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo deg gen 658e057ca98c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo deg gen 658e057ca98c construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo deg gen 658e057ca98c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L163-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L163-L168

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo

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
  {I : Subgroup D} {φ : D}
variable {rho : Representation R D M}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_deg_gen_658e057ca98c {N : ℕ} (d : D →* Multiplicative (ZMod N))
    (hdφ : d φ = Multiplicative.ofAdd 1) (f : Module.End R M) (m : M)
    (hS : geo f m N = 0) : geo f m (deg d φ) = m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«geo_deg_gen» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_deg_gen_658e057ca98c
