-- Prove2me | Theorems.hex_f5.hex_17.Thm_Formalism_MainNotions_BridgeLemma_locGen_gdd
-- name    : Formalism.MainNotions.BridgeLemma.locGen_gdd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:22:41.932159+00:00
-- url     : https://prove2.me/theorems/f517663a-b3b6-5213-bb34-1de07b23de0a
-- title:
--   Bridge Lemma: loc Gen gdd
-- statement:
--   The Bridge Lemma construction uses the loc Gen gdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L820-L828
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/GlobalConditionOfLocalAgreement.lean#L820-L828

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.BridgeLemma.locGen_gdd (p : PlF D) (c : D.host.F)
    (h : LocGen p ((D.host.ddE : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E)
      (algebraMap D.host.F D.host.E c)) (k ν : ℕ) :
    LocGen p (gdd (D := D) (k : ℤ) (ν : ℤ)) (algebraMap D.host.F D.host.E (((Lat.gS D : ℕ) : D.host.F) ^ k * c ^ ν)) := by sorry
