-- Prove2me | Theorems.hex_f1.hex_23.Thm_GlobalTheory_RatWeilOp_hasOp_one
-- name    : GlobalTheory.RatWeilOp.hasOp_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:16:42.268266+00:00
-- url     : https://prove2.me/theorems/f1231edc-de1e-5a1e-9e06-e0b59c92da3c
-- title:
--   Rat Weil Op: has Op one
-- statement:
--   The Rat Weil Op construction uses the has Op one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActFromBlocks.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActFromBlocks.lean#L83-L94

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RatWeilOp.hasOp_one {κ : Type} [Fintype κ] [DecidableEq κ] (ψ : AddChar (AF F) ℂ) : HasOp ψ (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) F) := by sorry
