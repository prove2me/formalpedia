-- Prove2me | Theorems.hex_f4.hex_d2.Thm_GlobalTheory_DualWeylDual_localization_dualFr_le
-- name    : GlobalTheory.DualWeylDual.localization_dualFr_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:55:53.843491+00:00
-- url     : https://prove2.me/theorems/f4d2b639-b9a7-595b-8b19-7f9e384a842c
-- title:
--   Dual Weyl Dual: localization dual Fr le
-- statement:
--   The Dual Weyl Dual construction uses the localization dual Fr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSmulMemOfLeLocP.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSmulMemOfLeLocP.lean#L29-L37

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_51.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSmulMemOfLeLocP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField IsDedekindDomain
open Formalism.L2.DIV (colLat IsBasisAt dualFr)
open Formalism.HermitianLatticesTheory (localization₂)
open scoped Matrix
open GlobalTheory GlobalTheory.DualWeylDual
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.DualWeylDual.localization_dualFr_le (w : HeightOneSpectrum (𝓞 K)) {M M' : Submodule (𝓞 K) (Fin N → K)}
    (hM : M.FG) (h : localization₂ w.asIdeal M ≤ localization₂ w.asIdeal M') :
    localization₂ w.asIdeal (dualFr M') ≤ localization₂ w.asIdeal (dualFr M) := by sorry
