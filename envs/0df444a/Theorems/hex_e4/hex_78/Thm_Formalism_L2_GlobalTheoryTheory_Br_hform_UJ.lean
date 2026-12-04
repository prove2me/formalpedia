-- Prove2me | Theorems.hex_e4.hex_78.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_UJ
-- name    : Formalism.L2.GlobalTheoryTheory.Br.hform_UJ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:17:19.063403+00:00
-- url     : https://prove2.me/theorems/e4785c57-fdf1-5e43-af06-2ad812301bbd
-- title:
--   Br: hform UJ
-- statement:
--   The Br construction uses the hform UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MulLatMulLat.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MulLatMulLat.lean#L32-L39

import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
variable {E : Type} [Field E] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.hform_UJ (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (g : Matrix (Fin n) (Fin n) E) (hg : cT σ g * J * g = J)
    (x y : Fin n → E) : hform σ J (g *ᵥ x) (g *ᵥ y) = hform σ J x y := by sorry
