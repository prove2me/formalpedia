-- Prove2me | Theorems.hex_ee.hex_7c.Thm_GlobalTheory_Proof_parabolic_and_constant_term_parabolicAndConstTermX
-- name    : GlobalTheory.Proof.parabolic_and_constant_term.parabolicAndConstTermX
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:15:45.774545+00:00
-- url     : https://prove2.me/theorems/ee7cd616-a067-5dbb-b43d-5877a70be0b2
-- title:
--   parabolic and constant term: parabolic And Const Term X
-- statement:
--   The parabolic and constant term construction uses the parabolic And Const Term X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonFieldTypeVanishingX.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonFieldTypeVanishingX.lean#L43-L43

import Mathlib
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Definitions.hex_72.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicAndConstantTermStatement
import Definitions.hex_82.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonFieldTypeVanishingStatement
import Definitions.hex_a4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EllipticPartStatement
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonFieldTypeVanishingX
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_T_parabolic_and_constant_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.parabolic_and_constant_term

theorem GlobalTheory.Proof.parabolic_and_constant_term.parabolicAndConstTermX : ParabolicAndConstTermX := by sorry
