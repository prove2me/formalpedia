-- Prove2me | Theorems.hex_dc.hex_39.Thm_Formalism_L2_GlobalTheoryTheory_Br_ga_herm
-- name    : Formalism.L2.GlobalTheoryTheory.Br.ga_herm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:17:10.484777+00:00
-- url     : https://prove2.me/theorems/dc391543-e43b-5cf1-9665-fd540f52e036
-- title:
--   Br: ga herm
-- statement:
--   The Br construction uses the ga herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MulLatMulLat.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/MulLatMulLat.lean#L45-L48

import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_a1.hex_7d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExtendOneMulVecSingleLast
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Definitions.hex_8e.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MulLatMulLat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.ga_herm (Tf : FormsTiedSym D u Ch chOf) (c : (D.fm u).clsP) (x y : Fin (D.R.N D.R.m) → D.host.E) :
    hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) ((Tf.til.ga c).1.1 *ᵥ x) ((Tf.til.ga c).1.1 *ᵥ y) =
      hform (sigD D : D.host.E →+* D.host.E) (gramN D D.R.m le_rfl) x y := by sorry
