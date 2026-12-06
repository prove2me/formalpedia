-- Prove2me | Theorems.hex_e4.hex_03.Thm_Formalism_BasicNotions_CmpTie_Incl_zt1
-- name    : Formalism.BasicNotions.CmpTie.Incl.zt1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:48:11.528295+00:00
-- url     : https://prove2.me/theorems/e403ef3d-0b6e-5222-8128-147af7ef9ab0
-- title:
--   Incl: zt1
-- statement:
--   The Incl construction uses the zt1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZeroEquiv.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZeroEquiv.lean#L7-L10

import Definitions.hex_9b.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafDefs
import Definitions.hex_94.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZeroEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]
set_option maxHeartbeats 200000

theorem Formalism.BasicNotions.CmpTie.Incl.zt1 (y : Reformulated.AutPerF.AcrisZero l (NC l)) :
    ((Cmp6.zeroEquiv l y : ACris.ACrisZero ℂ_[l] l) : Localization.Away ((l : ℕ) : AInf ℂ_[l] l)) =
      ((y : Reformulated.AutPerF.AcrisZero l (NC l)) : Reformulated.AutPerF.AinfInv l (NC l)) := by sorry
