-- Prove2me | Theorems.hex_e5.hex_25.Thm_UpperTheory_GalC_Alg_cutAct_mk
-- name    : UpperTheory.GalC.Alg.cutAct_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:20:48.28789+00:00
-- url     : https://prove2.me/theorems/e5254833-4b2f-5a99-8532-fd7c7eff9d54
-- title:
--   Alg: cut Act mk
-- statement:
--   The Alg construction uses the cut Act mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L99-L101

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
omit [IsDomain O]

theorem UpperTheory.GalC.Alg.cutAct_mk (f : T) (m : M) : cutAct T act S (resT T S f) ((outM T act S).mkQ m) = (outM T act S).mkQ (act f m) := by sorry
