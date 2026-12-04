-- Prove2me | Theorems.hex_f4.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_metric_disjoint_support_orthogonal
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.metric_disjoint_support_orthogonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:00:00.875349+00:00
-- url     : https://prove2.me/theorems/f4b9c166-5649-570d-b458-dfc9a529fd54
-- title:
--   S0: metric disjoint support orthogonal
-- statement:
--   The S0 construction uses the metric disjoint support orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/MetricDisjointSupportOrthogonal.lean#L55-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/MetricDisjointSupportOrthogonal.lean#L55-L115

import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_fb.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_MetricDisjointSupportOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.metric_disjoint_support_orthogonal (Tf : Forms0 D u) : MetricOrthogonalClasses D u := by sorry
