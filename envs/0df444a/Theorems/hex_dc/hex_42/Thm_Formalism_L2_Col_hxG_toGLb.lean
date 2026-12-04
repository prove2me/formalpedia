-- Prove2me | Theorems.hex_dc.hex_42.Thm_Formalism_L2_Col_hxG_toGLb
-- name    : Formalism.L2.Col.hxG_toGLb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:41:39.48112+00:00
-- url     : https://prove2.me/theorems/dc422b62-9038-5f4d-84f7-68da9b5d852f
-- title:
--   Col: hx G to GLb
-- statement:
--   The Col construction uses the hx G to GLb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvG.lean#L95-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvG.lean#L95-L109

import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec}

theorem Formalism.L2.Col.hxG_toGLb (i : ℕ) (hi : i ≤ D.R.m) (γ : UJ (CF.sigD D : D.host.E →+* D.host.E) (CF.gramN D i hi)) :
    Formalism.L2.Herm.toGLb (D.sp.X i).frame (hxG i hi γ).1 = Formalism.L2.Forms.reGL (CF.rankN D i hi).symm _ γ.1 := by sorry
