-- Prove2me | Theorems.hex_fa.hex_81.Thm_GlobalTheory_Mem_Col2_TC_colsTiedSym_chiFin0
-- name    : GlobalTheory.Mem.Col2.TC.colsTiedSym_chiFin0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:55:13.245921+00:00
-- url     : https://prove2.me/theorems/fa8143cc-c2cc-517e-9cea-d4a01fe00ac3
-- title:
--   TC: cols Tied Sym chi Fin0
-- statement:
--   The TC construction uses the cols Tied Sym chi Fin0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSymmetricColumnFormsStepZeroFiniteCharacte.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSymmetricColumnFormsStepZeroFiniteCharacte.lean#L11-L16

import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_5b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsTiedSymChiZeroFinite
import Definitions.hex_30.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimitiveRootsCoeffFieldTrueColumnsStatement
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_d3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSymmetricColumnFormsStepZeroFiniteCharacte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC

theorem GlobalTheory.Mem.Col2.TC.colsTiedSym_chiFin0 : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∃ C : ColsTiedSym (I.rec7 l Z), ∀ u, Formalism.MainNotions.RT.ChiFin0 (C.forms u) := by sorry
