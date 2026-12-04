-- Prove2me | Theorems.hex_fa.hex_ff.Thm_PositivityTheory_Mirab_Restr_mem_upU
-- name    : PositivityTheory.Mirab.Restr.mem_upU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:12:14.94132+00:00
-- url     : https://prove2.me/theorems/faffd521-2bb6-51a4-9738-49251d6fcd51
-- title:
--   Restr: mem up U
-- statement:
--   The Restr construction uses the mem up U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RegularisedThetaMirabolic/CuspidalMirabolic/CuspidalRestrictsToInduced.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RegularisedThetaMirabolic/CuspidalMirabolic/CuspidalRestrictsToInduced.lean#L98-L100

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_58.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalWhittaker
import Definitions.hex_3e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_GelfandGraevMultOneHolds
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Definitions.hex_80.hex_3b.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_IndFacts
import Definitions.hex_69.hex_37.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_CuspidalRestrictsToInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Mirab PositivityTheory.Mirab.Restr
variable {k : Type} [Field k] {d : ℕ}

theorem PositivityTheory.Mirab.Restr.mem_upU {u : GL (Fin d) k} : u ∈ upU d k ↔
    (∀ i j : Fin d, j < i → (u : Matrix (Fin d) (Fin d) k) i j = 0) ∧ ∀ i, (u : Matrix (Fin d) (Fin d) k) i i = 1 := by sorry
