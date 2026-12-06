-- Prove2me | Theorems.hex_e9.hex_5c.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_convP
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.convP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:28:57.73861+00:00
-- url     : https://prove2.me/theorems/e95cafc3-2ec8-59cc-8ca1-4f37bf0b9f06
-- title:
--   Sw Loc Fin: conv P
-- statement:
--   The Sw Loc Fin construction uses the conv P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ExistsLatticeNormGePow.lean#L234-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ExistsLatticeNormGePow.lean#L234-L344

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open scoped TensorProduct Matrix ENNReal NNReal

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.convP : ConvP := by sorry
