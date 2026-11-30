-- Prove2me | Theorems.hex_fc.hex_ca.Thm_GlobalTheory_GaussInner_pr_comm
-- name    : GlobalTheory.GaussInner.pr_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:42:34.888479+00:00
-- url     : https://prove2.me/theorems/fcca7a6b-b075-5faa-ba3d-12f7ba09eb48
-- title:
--   Gauss Inner: pr comm
-- statement:
--   The Gauss Inner construction uses the pr comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L107-L108

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPowerSeries GlobalTheory.FockSeq
open GlobalTheory GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
omit [DecidableEq σ]

theorem GlobalTheory.GaussInner.pr_comm (E E' : dil σ) : pr ht E E' = pr ht E' E := by sorry
