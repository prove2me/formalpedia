-- Prove2me | Theorems.hex_ec.hex_b2.Thm_GlobalTheory_CompanionTheory_KunGlue_MvSum_eSh_cls
-- name    : GlobalTheory.CompanionTheory.KunGlue.MvSum.eSh_cls
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:41:39.483486+00:00
-- url     : https://prove2.me/theorems/ecb2f08c-7598-57e6-857b-ee8373ac4320
-- title:
--   Mv Sum: e Sh cls
-- statement:
--   The Mv Sum construction uses the e Sh cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShiftSumDifferentialCompat.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShiftSumDifferentialCompat.lean#L136-L139

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedComplexCohomologyStatement
import Definitions.hex_c9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectSumComplexCohomologyStatement
import Definitions.hex_84.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectSumSystemDescendsStatement
import Definitions.hex_13.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedSystemDescendsStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Definitions.hex_59.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftSumDifferentialCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.MvSum
variable {K : Type} [Field K]
variable {I : Type 1} [DecidableEq I]

theorem GlobalTheory.CompanionTheory.KunGlue.MvSum.eSh_cls (ς : ℤˣ) {k : ℕ} (C : Cx.{1} K) {m n : ℕ} (h : m + k = n) (y : (Sh ς k C).X n)
    (hy : (Sh ς k C).d n y = 0) (hy' : C.d m (y ⟨m, h⟩) = 0) :
    eSh ς C h (C.cls (y ⟨m, h⟩) hy') = (Sh ς k C).cls y hy := by sorry
