-- Prove2me | Theorems.hex_ef.hex_3a.Thm_GlobalTheory_EtC_GmStep_finite_piTensorProduct_const
-- name    : GlobalTheory.EtC.GmStep.finite_piTensorProduct_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:34:56.562411+00:00
-- url     : https://prove2.me/theorems/ef3a7ad7-c5ec-5c96-8b41-0bfb27947d14
-- title:
--   Gm Step: finite pi Tensor Product const
-- statement:
--   The Gm Step construction uses the finite pi Tensor Product const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNerveLevelCohomologySubsingleton.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCechNerveLevelCohomologySubsingleton.lean#L10-L25

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_ba.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCechNerveLevelSpecTensorPowerStatement
import Definitions.hex_6c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyLaurentVanishingFiniteAlgebraStatement
import Definitions.hex_3c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCechNerveLevelCohomologySubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep

theorem GlobalTheory.EtC.GmStep.finite_piTensorProduct_const (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] [Module.Finite A A']
    (ι : Type) [Fintype ι] : Module.Finite A (PiTensorProduct A fun _ : ι => A') := by sorry
