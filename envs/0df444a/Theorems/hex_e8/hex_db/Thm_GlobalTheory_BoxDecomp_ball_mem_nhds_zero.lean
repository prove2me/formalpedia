-- Prove2me | Theorems.hex_e8.hex_db.Thm_GlobalTheory_BoxDecomp_ball_mem_nhds_zero
-- name    : GlobalTheory.BoxDecomp.ball_mem_nhds_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:59:47.112854+00:00
-- url     : https://prove2.me/theorems/e8dbe555-8640-5d3e-b414-889e0eb51ce8
-- title:
--   Box Decomp: ball mem nhds zero
-- statement:
--   The Box Decomp construction uses the ball mem nhds zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatMemSpanCoordinateBoxIndicators.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatMemSpanCoordinateBoxIndicators.lean#L15-L29

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMemSpanCoordinateBoxIndicators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.BoxDecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem GlobalTheory.BoxDecomp.ball_mem_nhds_zero (v : Pl F) (N : ℕ) :
    {y : Fv F v | Valued.v y ≤ WithZero.exp (-(N : ℤ))} ∈ 𝓝 (0 : Fv F v) := by sorry
