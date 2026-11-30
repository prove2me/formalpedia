-- Prove2me | Theorems.hex_dd.hex_88.Thm_ReciprocityTheory_MultiplicativeHeights_integralClosureRank
-- name    : ReciprocityTheory.MultiplicativeHeights.integralClosureRank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:04:09.20388+00:00
-- url     : https://prove2.me/theorems/dd88b156-74da-4011-8b15-b847e3d36b19
-- title:
--   Multiplicative Heights: integral Closure Rank
-- statement:
--   The Multiplicative Heights construction uses the integral Closure Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/IntegralClosureRankAndResidueTrdegLe.lean#L6-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/IntegralClosureRankAndResidueTrdegLe.lean#L6-L52

import Mathlib
import Definitions.hex_4b.hex_b6.Def_ReciprocityTheory_SemistableReduction_ComapInclusionIsLocalHom
import Definitions.hex_03.hex_bc.Def_ReciprocityTheory_SemistableReduction_IntegralClosureRankAndResidueTrdegLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights

theorem ReciprocityTheory.MultiplicativeHeights.integralClosureRank (O F L : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] [Algebra O L] [IsScalarTower O F L] :
    IsDedekindDomain (integralClosure O L) ∧ Module.Finite O (integralClosure O L) ∧
      Module.Free O (integralClosure O L) ∧
      Module.finrank O (integralClosure O L) = Module.finrank F L ∧
      {Q : Ideal (integralClosure O L) | Q.IsMaximal}.Finite ∧
      ∑ᶠ Q : {Q : Ideal (integralClosure O L) // Q.IsMaximal},
          Q.1.ramificationIdx O * Q.1.inertiaDeg O = Module.finrank F L := by sorry
