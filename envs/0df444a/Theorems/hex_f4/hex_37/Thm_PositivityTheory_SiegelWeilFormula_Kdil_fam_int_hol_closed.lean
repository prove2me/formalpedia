-- Prove2me | Theorems.hex_f4.hex_37.Thm_PositivityTheory_SiegelWeilFormula_Kdil_fam_int_hol_closed
-- name    : PositivityTheory.SiegelWeilFormula.Kdil.fam_int_hol_closed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:57:54.370474+00:00
-- url     : https://prove2.me/theorems/f4376093-c191-5fe1-b88b-efdaa205cb1d
-- title:
--   Kdil: fam int hol closed
-- statement:
--   The Kdil construction uses the fam int hol closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/LocAlgPf.lean#L67-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/DilationDecomposition/LocAlgPf.lean#L67-L67

import Definitions.hex_4d.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocAlg
import Definitions.hex_b4.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDecompositionUpperHalfSpaceStatement
import Definitions.hex_3b.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivGaussianExponentialAtZeroStatement
import Definitions.hex_87.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivIntegralGaussianExponentialStatement
import Definitions.hex_59.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivEqOfEqOnRealSegmentStatement
import Definitions.hex_d6.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatCellParabolicUnipotentFactorizationStatement
import Definitions.hex_6f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicParameterIntegralGaussianBoundStatement
import Definitions.hex_3d.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierInjectiveMatrixSpaceStatement
import Definitions.hex_e1.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_LocAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
open PositivityTheory.Rg.Sw.Glob (actZ)
open Matrix
variable {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.Kdil.fam_int_hol_closed : type_of% @fam_int_hol_pf := by sorry
