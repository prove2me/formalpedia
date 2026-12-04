-- Prove2me | Theorems.hex_f7.hex_bb.Thm_UpperTheory_V_TR_CuspSub_Iso_hasInfChar
-- name    : UpperTheory.V.TR.CuspSub.Iso.hasInfChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:01.166499+00:00
-- url     : https://prove2.me/theorems/f7bbf3df-00c2-5e07-bbc2-fbd3f73d1a08
-- title:
--   Iso: has Inf Char
-- statement:
--   The Iso construction uses the has Inf Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RTwist.lean#L471-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RTwist.lean#L471-L478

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
open UpperTheory.V.TR.CuspSub
variable (π π' : CuspSub E a)
variable {π π'}

theorem UpperTheory.V.TR.CuspSub.Iso.hasInfChar (h : Iso π π') {τ : InfinitePlace E} {m : Multiset ℂ} (hm : π.HasInfChar τ m) : π'.HasInfChar τ m := by sorry
