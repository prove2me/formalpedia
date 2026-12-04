-- Prove2me | Theorems.hex_f5.hex_dd.Thm_GlobalTheory_UnrChar_exists_padic_of_compat
-- name    : GlobalTheory.UnrChar.exists_padic_of_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:40.583004+00:00
-- url     : https://prove2.me/theorems/f5dd9970-4b78-5f3a-8964-c81a0a09be40
-- title:
--   Unr Char: exists padic of compat
-- statement:
--   The Unr Char construction uses the exists padic of compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPadicDecompositionHomExists.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPadicDecompositionHomExists.lean#L20-L23

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_1c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusAndExponentModEq
import Definitions.hex_dc.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPowOfPowPowEqSelfStatement
import Definitions.hex_d4.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntOfCompatibleZmodPowStatement
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntContinuousHomNormalizeOneStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobAtPlaceOverPrimeStatement
import Definitions.hex_4b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPadicDecompositionHomExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Pointwise
open GlobalTheory GlobalTheory.UnrChar

theorem GlobalTheory.UnrChar.exists_padic_of_compat (p : ℕ) [Fact p.Prime] (c : ∀ n : ℕ, ZMod (p ^ n))
    (hc : ∀ n₁ n₂ (h : n₁ ≤ n₂), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n₁)) (c n₂) = c n₁) :
    ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = c n := by sorry
