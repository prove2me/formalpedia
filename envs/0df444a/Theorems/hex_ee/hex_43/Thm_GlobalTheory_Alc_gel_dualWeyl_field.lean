-- Prove2me | Theorems.hex_ee.hex_43.Thm_GlobalTheory_Alc_gel_dualWeyl_field
-- name    : GlobalTheory.Alc.gel_dualWeyl_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:41.924115+00:00
-- url     : https://prove2.me/theorems/ee43ccb5-f7ab-54da-bdd1-7ebc4897e1b9
-- title:
--   Alc: gel dual Weyl field
-- statement:
--   The Alc construction uses the gel dual Weyl field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceRowOperatorPowerDualWeylFieldSmul.lean#L33-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceRowOperatorPowerDualWeylFieldSmul.lean#L33-L55

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_d1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsRelationsDivPowBaseChangStatement
import Definitions.hex_50.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylHighestWeightStatement
import Definitions.hex_f7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylFieldSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.gel_dualWeyl_field : ∀ (k : Type) [Field k] (N : ℕ) (ν : Fin N → ℕ), Antitone ν → ∀ j : ℕ,
    ∀ f ∈ dualWeyl k N N ν, gel k N N j f = hcVal k (fun i => (ν i : k)) j • f := by sorry
