-- Prove2me | Theorems.hex_db.hex_7a.Thm_UpperTheory_V_KH_maxIndep
-- name    : UpperTheory.V.KH.maxIndep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:20:13.192577+00:00
-- url     : https://prove2.me/theorems/db7a4a12-2429-4688-bef6-b9ff47152c5d
-- title:
--   KH: max Indep
-- statement:
--   The KH construction uses the max Indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/MaxIndep.lean#L5-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/MaxIndep.lean#L5-L62

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_d6.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_MaxIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.maxIndep :
    ∀ (M : Type) [AddCommGroup M] [IsAddTorsionFree M] (s t : Set M), s ⊆ t →
      LinearIndepOn ℤ id s → ∃ b : Set M, s ⊆ b ∧ b ⊆ t ∧ LinearIndepOn ℤ id b ∧
        ∀ x ∈ t, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ b := by sorry
