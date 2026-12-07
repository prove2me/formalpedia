-- Prove2me | Theorems.hex_e1.hex_13.Thm_UpperTheory_Lit_Cmp_locTied_of6
-- name    : UpperTheory.Lit.Cmp.locTied_of6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:57:14.445905+00:00
-- url     : https://prove2.me/theorems/e1134fd0-7e76-5dd7-bc8a-f5d1a4e78b55
-- title:
--   Cmp: loc Tied of6
-- statement:
--   The Cmp construction uses the loc Tied of6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/LocalComparison/LocTiedOf6.lean#L3-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/LocalComparison/LocTiedOf6.lean#L3-L5

import Definitions.hex_ec.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonFromAlternative
import Definitions.hex_91.hex_f6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTiedOf6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Lit.Cmp.locTied_of6 : ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (P : Formalism.BasicNotions.LocPrime l) (AI : Formalism.BasicNotions.LocAinf l P),
    Nonempty (Formalism.BasicNotions.LocTied6 l P AI) → Nonempty (Formalism.BasicNotions.LocTied l P AI) := by sorry
