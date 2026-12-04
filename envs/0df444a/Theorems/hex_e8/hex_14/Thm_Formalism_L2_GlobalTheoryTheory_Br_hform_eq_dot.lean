-- Prove2me | Theorems.hex_e8.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_eq_dot
-- name    : Formalism.L2.GlobalTheoryTheory.Br.hform_eq_dot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:17:06.896094+00:00
-- url     : https://prove2.me/theorems/e8148cce-fcc2-5a19-a21c-533ad879803a
-- title:
--   Br: hform eq dot
-- statement:
--   The Br construction uses the hform eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MulLatMulLat.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MulLatMulLat.lean#L27-L30

import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Theorems.hex_d7.hex_8e.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_eq_dot
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot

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

theorem Formalism.L2.GlobalTheoryTheory.Br.hform_eq_dot (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) :
    hform σ J x y = dotProduct (fun i => σ (x i)) (J *ᵥ y) := by sorry
