-- Prove2me | Theorems.hex_e3.hex_b5.Thm_UpperTheory_PicD_Data_diff_mapDegZero
-- name    : UpperTheory.PicD.Data.diff_mapDegZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:08.835571+00:00
-- url     : https://prove2.me/theorems/e3b51ecd-1ea4-4df2-890e-e308d41bf18b
-- title:
--   Data: diff map Deg Zero
-- statement:
--   The Data construction uses the diff map Deg Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PicData.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PicData.lean#L74-L77

import Mathlib
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueBaseChangeEqOfMem
import Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct
noncomputable section
open UpperTheory UpperTheory.PicD
open UpperTheory.PicD.Data
variable (P : Data)

theorem UpperTheory.PicD.Data.diff_mapDegZero {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : P.S0.obj (CommRingCat.of R)) :
    P.dd S (P.r0 f x) = P.r1 f (P.dd R x) := by sorry
