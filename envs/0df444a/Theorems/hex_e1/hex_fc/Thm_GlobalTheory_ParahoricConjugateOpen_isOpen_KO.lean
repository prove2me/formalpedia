-- Prove2me | Theorems.hex_e1.hex_fc.Thm_GlobalTheory_ParahoricConjugateOpen_isOpen_KO
-- name    : GlobalTheory.ParahoricConjugateOpen.isOpen_KO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:03:04.914064+00:00
-- url     : https://prove2.me/theorems/e1fc70a1-e6f3-56c5-90ce-388caf1cf2cb
-- title:
--   Parahoric Conjugate Open: is Open KO
-- statement:
--   The Parahoric Conjugate Open construction uses the is Open KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjParahoric.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjParahoric.lean#L32-L33

import Mathlib
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_50.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMulMatrixVolumeOpenSubgroupIntegralGLStatement
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProdStatement
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBoxStatement
import Definitions.hex_4a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwiseStatement
import Definitions.hex_c1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjParahoric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition
open GlobalTheory GlobalTheory.ParahoricConjugateOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ParahoricConjugateOpen.isOpen_KO (n : Type) [Fintype n] [DecidableEq n] : IsOpen (KO k n : Set (GL n k)) := by sorry
