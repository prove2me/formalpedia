-- Prove2me | Theorems.hex_ee.hex_c7.Thm_P2M_PositivityTheory_RgUd_Prod_Pos2_nabs_pos__21ed0abc7323
-- name    : P2M_PositivityTheory_RgUd_Prod_Pos2_nabs_pos__21ed0abc7323
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:03:23.499637+00:00
-- url     : https://prove2.me/theorems/eec75efc-19b4-5e1b-9e3d-19acb1ece49b
-- title:
--   P2 M Positivity Theory Rg Ud Prod Pos2 nabs pos  21ed0abc7323: P2 M Positivity Theory Rg Ud Prod Pos2 nabs pos  21ed0abc7323
-- statement:
--   The P2 M Positivity Theory Rg Ud Prod Pos2 nabs pos  21ed0abc7323 construction uses the P2 M Positivity Theory Rg Ud Prod Pos2 nabs pos  21ed0abc7323 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean#L193-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/SubquotientBounds/LeOfSubsingletonSubQuot.lean#L193-L193

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_Prod_Pos2_nabs_pos__21ed0abc7323 (x : kˣ) : 0 < nabs k x := by sorry

alias «PositivityTheory».«RgUd».«Prod».«Pos2».«nabs_pos'» := P2M_PositivityTheory_RgUd_Prod_Pos2_nabs_pos__21ed0abc7323
