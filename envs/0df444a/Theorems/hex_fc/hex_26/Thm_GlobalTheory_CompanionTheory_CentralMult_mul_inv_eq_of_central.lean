-- Prove2me | Theorems.hex_fc.hex_26.Thm_GlobalTheory_CompanionTheory_CentralMult_mul_inv_eq_of_central
-- name    : GlobalTheory.CompanionTheory.CentralMult.mul_inv_eq_of_central
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:49.137317+00:00
-- url     : https://prove2.me/theorems/fc26066e-a24e-5186-a98a-b54d29eceaac
-- title:
--   Central Mult: mul inv eq of central
-- statement:
--   The Central Mult construction uses the mul inv eq of central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvEqOfCentral.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvEqOfCentral.lean#L25-L30

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Definitions.hex_c6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvEqOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralMult
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem GlobalTheory.CompanionTheory.CentralMult.mul_inv_eq_of_central {G : Type} [Group G] {z x a b q r : G} (hz : ∀ g, z * g = g * z)
    (ha : a * x = z * q) (hb : b * x = z * r) : a * b⁻¹ = q * r⁻¹ := by sorry
