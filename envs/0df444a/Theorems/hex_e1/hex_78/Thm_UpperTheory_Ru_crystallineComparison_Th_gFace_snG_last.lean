-- Prove2me | Theorems.hex_e1.hex_78.Thm_UpperTheory_Ru_crystallineComparison_Th_gFace_snG_last
-- name    : UpperTheory.Ru.crystallineComparison.Th.gFace_snG_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:11.501501+00:00
-- url     : https://prove2.me/theorems/e178a98e-073a-5a52-a9f8-aeb63d0f9754
-- title:
--   Th: g Face sn G last
-- statement:
--   The Th construction uses the g Face sn G last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/GFaceSnGCastSucc.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/GFaceSnGCastSucc.lean#L35-L38

import Definitions.hex_e5.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VanishOfExact
import Definitions.hex_83.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceSnocCastSucc
import Definitions.hex_85.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GFaceSnGCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
variable {P : C ⥤ Type}

theorem UpperTheory.Ru.crystallineComparison.Th.gFace_snG_last {m : ℕ} {B : C} (g : Gen P m B) (z : P.obj B) (h : (P.map g.2) (g.1.obj (Fin.last m)).2 = z) :
    gFace P (Fin.last (m + 1)) (snG g z h) = g := by sorry
