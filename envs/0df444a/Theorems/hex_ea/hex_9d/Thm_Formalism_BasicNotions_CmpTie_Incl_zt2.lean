-- Prove2me | Theorems.hex_ea.hex_9d.Thm_Formalism_BasicNotions_CmpTie_Incl_zt2
-- name    : Formalism.BasicNotions.CmpTie.Incl.zt2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:49:36.45729+00:00
-- url     : https://prove2.me/theorems/ea9d8737-f6a3-5c56-91d8-8fa826aa8e29
-- title:
--   Incl: zt2
-- statement:
--   The Incl construction uses the zt2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/Zt2.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/Zt2.lean#L7-L8

import Definitions.hex_9b.hex_0b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafDefs
import Definitions.hex_89.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_Zt2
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

theorem Formalism.BasicNotions.CmpTie.Incl.zt2 (z : Reformulated.AutPerF.AinfInv l (NC l)) :
    toBDeRhamPlus (↥(normInteger ℂ_[l])) l z = algebraMap (Reformulated.AutPerF.AinfInv l (NC l)) (Reformulated.AutPerF.BdRPlus l (NC l)) z := by sorry
