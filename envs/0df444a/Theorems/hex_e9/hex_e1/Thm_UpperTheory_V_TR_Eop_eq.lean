-- Prove2me | Theorems.hex_e9.hex_e1.Thm_UpperTheory_V_TR_Eop_eq
-- name    : UpperTheory.V.TR.Eop_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:57:34.438262+00:00
-- url     : https://prove2.me/theorems/e9e15b98-fdca-5ffe-9f9f-350df465b856
-- title:
--   TR: Eop eq
-- statement:
--   The TR construction uses the Eop eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RTwist.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RTwist.lean#L37-L37

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_c7.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RChar2
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
open Classical

theorem UpperTheory.V.TR.Eop_eq (v : InfinitePlace E) (i j : Fin a) : Eop v i j = lieS E a i j (Pi.single v 1) := by sorry
