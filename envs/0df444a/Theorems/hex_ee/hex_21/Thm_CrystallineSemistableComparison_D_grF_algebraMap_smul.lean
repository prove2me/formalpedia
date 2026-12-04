-- Prove2me | Theorems.hex_ee.hex_21.Thm_CrystallineSemistableComparison_D_grF_algebraMap_smul
-- name    : CrystallineSemistableComparison.D.grF_algebraMap_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:06:58.920652+00:00
-- url     : https://prove2.me/theorems/ee212d90-dddc-5219-b96f-a54c926c2d75
-- title:
--   D: gr F algebra Map smul
-- statement:
--   The D construction uses the gr F algebra Map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean#L106-L110

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]

theorem CrystallineSemistableComparison.D.grF_algebraMap_smul (h : RGr l) (A : PAlg l) (n r : ℕ) (a : Ainf l) (z : (FilF l n r).obj A) (x : A.W) (hx : fv z - A.toAcr n x * A.dxi n r ∈ A.Fil n (r + 1))
    (hm : fv (algebraMap (Ainf l) (Acris l) a • z) - A.toAcr n (A.sW a * x) * A.dxi n r ∈ A.Fil n (r + 1)) :
    grF h A n r (algebraMap (Ainf l) (Acris l) a • z) = RingHom.id (Ainf l) a • grF h A n r z := by sorry
