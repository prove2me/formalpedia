-- Prove2me | Theorems.hex_f3.hex_2f.Thm_GlobalTheory_MemLoc_FilPrincipal_regular_of_isDomain
-- name    : GlobalTheory.MemLoc.FilPrincipal.regular_of_isDomain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:40:49.266764+00:00
-- url     : https://prove2.me/theorems/f32f6d2b-e963-5f5c-af8c-b31b87525a7f
-- title:
--   Fil Principal: regular of is Domain
-- statement:
--   The Fil Principal construction uses the regular of is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L37-L51

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfIsDomainAndAinfInvPInjectiveStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FilPrincipal
variable {R : Type} [CommRing R] {I : Ideal R} {a : R}

theorem GlobalTheory.MemLoc.FilPrincipal.regular_of_isDomain [IsDomain R] (h : I = Ideal.span {a}) (ha : a ≠ 0) (y : AdicCompletion I R)
    (hy : algebraMap R (AdicCompletion I R) a * y = 0) : y = 0 := by sorry
