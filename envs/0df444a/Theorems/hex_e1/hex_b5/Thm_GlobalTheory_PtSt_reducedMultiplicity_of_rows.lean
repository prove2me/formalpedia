-- Prove2me | Theorems.hex_e1.hex_b5.Thm_GlobalTheory_PtSt_reducedMultiplicity_of_rows
-- name    : GlobalTheory.PtSt.reducedMultiplicity_of_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:09.375487+00:00
-- url     : https://prove2.me/theorems/e1b567b2-bb56-58e5-9c65-fbf3feb95af5
-- title:
--   Pt St: reduced Multiplicity of rows
-- statement:
--   The Pt St construction uses the reduced Multiplicity of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedFormOfLocalInputs.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReducedFormOfLocalInputs.lean#L32-L38

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_93.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedFormOfLocalInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtSt
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy

theorem GlobalTheory.PtSt.reducedMultiplicity_of_rows :
    ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7), GlobalTheory.NRows.Inputs hL D → GlobalTheory.NRows.Rows D → SumRepresentations.ReducedMultiplicityStatement D := by sorry
