-- Prove2me | Theorems.hex_df.hex_da.Thm_UpperTheory_V_Alg_M_kill_holds
-- name    : UpperTheory.V.Alg.M.kill_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:42.325093+00:00
-- url     : https://prove2.me/theorems/dfda45b5-ffad-5d2c-b0a4-37e79395a0c0
-- title:
--   M: kill holds
-- statement:
--   The M construction uses the kill holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/KillHolds.lean#L25-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/KillHolds.lean#L25-L64

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_da.hex_13.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIrr
import Definitions.hex_6b.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_KillHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M

theorem UpperTheory.V.Alg.M.kill_holds :
    ∀ (k : ℕ) (X : HidaSetting k) (F : X.Mod), F.IsGr X.𝒜 → ∀ (J J' : Ideal X.B) (n : ℕ),
      (J.map (algebraMap X.B X.R) * Irr X.𝒜) ^ n ≤ F.Ann ⊔ J'.map (algebraMap X.B X.R) →
      ∀ᶠ d in atTop, J ^ n • F.gr d ≤ J' • F.gr d := by sorry
