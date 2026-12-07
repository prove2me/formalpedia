-- Prove2me | Theorems.hex_fe.hex_17.Thm_Formalism_BasicNotions_CmpTie_locTied6_F
-- name    : Formalism.BasicNotions.CmpTie.locTied6_F
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:56:25.673675+00:00
-- url     : https://prove2.me/theorems/fe17e6b8-eca7-5a4a-aa67-debe2f16c5cd
-- title:
--   Cmp Tie: loc Tied6 F
-- statement:
--   The Cmp Tie construction uses the loc Tied6 F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LocalComparisonFromAlternative.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LocalComparisonFromAlternative.lean#L20-L22

import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Definitions.hex_c5.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LogarithmCompat
import Definitions.hex_da.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFIncl
import Definitions.hex_cb.hex_47.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocTied6OfCmp
import Definitions.hex_76.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonOfComparison
import Definitions.hex_ec.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonFromAlternative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per

theorem Formalism.BasicNotions.CmpTie.locTied6_F : ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (P : Formalism.BasicNotions.LocPrime l) (AI : Formalism.BasicNotions.LocAinf l P),
    Nonempty (Formalism.BasicNotions.LocTied l P AI) → Nonempty (Formalism.BasicNotions.LocTied6 l P AI) := by sorry
