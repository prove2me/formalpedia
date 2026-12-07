-- Prove2me | Theorems.hex_f6.hex_c2.Thm_UpperTheory_GalC_nchTie_tr
-- name    : UpperTheory.GalC.nchTie_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:36:22.433312+00:00
-- url     : https://prove2.me/theorems/f6c2bc85-42f3-5658-852c-7437456be720
-- title:
--   Gal C: nch Tie tr
-- statement:
--   The Gal C construction uses the nch Tie tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/NchTieTr.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/NchTieTr.lean#L19-L24

import Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_NchTieTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} (Λ : CutD D)
set_option maxHeartbeats 1600000

theorem UpperTheory.GalC.nchTie_tr {x : NChoice D} (H : NChTie D x) : NChTie (cut D Λ) (nchTr Λ x) := by sorry
