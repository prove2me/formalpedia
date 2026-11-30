-- Prove2me | Theorems.hex_de.hex_b9.Thm_UpperTheory_V_Fb_matEq_apply
-- name    : UpperTheory.V.Fb.matEq_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:01:28.670443+00:00
-- url     : https://prove2.me/theorems/deb9a9b2-c032-5163-96b8-d4cbf24c1893
-- title:
--   Fb: mat Eq apply
-- statement:
--   The Fb construction uses the mat Eq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean#L28-L29

import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}

theorem UpperTheory.V.Fb.matEq_apply (x : Matrix (Fin a) (Fin a) (TR.Rinf E)) (i j : Fin a) :
    (matEq E a x : Matrix (Fin a) (Fin a) (mixedSpace E)) i j = mixEq E (x i j) := by sorry
