-- Prove2me | Theorems.hex_dd.hex_a1.Thm_GlobalTheory_CompanionTheory_CuspTransfer_measurableSet_splitFd
-- name    : GlobalTheory.CompanionTheory.CuspTransfer.measurableSet_splitFd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:17:28.106694+00:00
-- url     : https://prove2.me/theorems/dda1c72a-b4dc-5886-9225-c21bba7bd0b7
-- title:
--   Cusp Transfer: measurable Set split Fd
-- statement:
--   The Cusp Transfer construction uses the measurable Set split Fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainSplitCentreProduct.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainSplitCentreProduct.lean#L79-L85

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_dd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicGLNormOneSplitStatement
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_c2.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.CompanionTheory.CuspTransfer
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.CuspTransfer.measurableSet_splitFd (ha : 0 < a) : MeasurableSet (splitFd E a) := by sorry
