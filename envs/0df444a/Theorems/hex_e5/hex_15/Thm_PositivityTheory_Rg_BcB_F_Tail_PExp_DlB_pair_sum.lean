-- Prove2me | Theorems.hex_e5.hex_15.Thm_PositivityTheory_Rg_BcB_F_Tail_PExp_DlB_pair_sum
-- name    : PositivityTheory.Rg.BcB.F.Tail.PExp.DlB.pair_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:47:30.976773+00:00
-- url     : https://prove2.me/theorems/e515d9c9-9879-50c3-bae0-0a70ad9c0e82
-- title:
--   Dl B: pair sum
-- statement:
--   The Dl B construction uses the pair sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LeOfAddNegOne.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LeOfAddNegOne.lean#L14-L33

import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_c7.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueCardEqAbsNormStatement
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LeOfAddNegOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.CuspRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.PExp PositivityTheory.Rg.BcB.F.Tail.PExp.DlB

theorem PositivityTheory.Rg.BcB.F.Tail.PExp.DlB.pair_sum (N : ℕ) (x : Fin N → ℤ) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (x i - x j) =
      ∑ i : Fin N, ((N : ℤ) - 1 - 2 * (i : ℕ)) * x i := by sorry
