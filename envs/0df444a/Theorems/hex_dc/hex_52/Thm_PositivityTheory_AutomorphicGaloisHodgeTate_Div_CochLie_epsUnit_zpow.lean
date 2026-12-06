-- Prove2me | Theorems.hex_dc.hex_52.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_epsUnit_zpow
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.epsUnit_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:41.170688+00:00
-- url     : https://prove2.me/theorems/dc52e29d-316e-5ad6-a5d2-ef2718c18578
-- title:
--   Coch Lie: eps Unit zpow
-- statement:
--   The Coch Lie construction uses the eps Unit zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L47-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L47-L72

import Definitions.hex_07.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
import Definitions.hex_7d.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_PCocharToLie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.Div PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie

theorem PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.epsUnit_zpow (K : Type) [Field K] (m : ℤ) :
    ((epsUnit K ^ m : (DualNumber K)ˣ) : DualNumber K) =
      1 + DualNumber.eps * algebraMap K (DualNumber K) (m : K) := by sorry
