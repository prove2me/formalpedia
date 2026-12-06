-- Prove2me | Theorems.hex_f9.hex_59.Thm_GlobalTheory_CompanionTheory_GE_NonPrime_smul_mem_secs
-- name    : GlobalTheory.CompanionTheory.GE.NonPrime.smul_mem_secs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:14:52.015735+00:00
-- url     : https://prove2.me/theorems/f9590511-1e41-556c-a9fe-01f6c7c0029d
-- title:
--   Non Prime: smul mem secs
-- statement:
--   The Non Prime construction uses the smul mem secs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceProductIdeal.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceProductIdeal.lean#L32-L35

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_12.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedSystemKilledByIdealStatement
import Definitions.hex_c5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystemStatement
import Definitions.hex_d3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProductIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.NonPrime
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.GE.NonPrime.smul_mem_secs {E : X.Modules} (S : Subobject E) {V : X.Opens} (a : Γ(X, V)) {x : Γ(E, V)}
    (hx : x ∈ secs S V) : a • x ∈ secs S V := by sorry
