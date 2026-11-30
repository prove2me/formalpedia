-- Prove2me | Theorems.hex_df.hex_4a.Thm_UpperTheory_PicD_Data_mapDegZero_comp
-- name    : UpperTheory.PicD.Data.mapDegZero_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:22.519315+00:00
-- url     : https://prove2.me/theorems/df4a8d0d-f73c-5794-bff8-4a4f59f3bc01
-- title:
--   Data: map Deg Zero comp
-- statement:
--   The Data construction uses the map Deg Zero comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PicData.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PicData.lean#L66-L68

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

theorem UpperTheory.PicD.Data.mapDegZero_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (x : P.S0.obj (CommRingCat.of R)) : P.r0 g (P.r0 f x) = P.r0 (g.comp f) x := by sorry
