-- Prove2me | Theorems.hex_ec.hex_c3.Thm_P2M_GlobalTheory_MemLoc_FilPrincipal_eval__surj_f884991ac77a
-- name    : P2M_GlobalTheory_MemLoc_FilPrincipal_eval__surj_f884991ac77a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:56.054606+00:00
-- url     : https://prove2.me/theorems/ecc3a97f-9a0d-5ef3-87d5-671490443850
-- title:
--   P2 M Global Theory Mem Loc Fil Principal eval  surj f884991ac77a: P2 M Global Theory Mem Loc Fil Principal eval  surj f884991ac77a
-- statement:
--   The P2 M Global Theory Mem Loc Fil Principal eval  surj f884991ac77a construction uses the P2 M Global Theory Mem Loc Fil Principal eval  surj f884991ac77a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRPlusFiltrationEqFontaineXiPow.lean#L32-L35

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

theorem P2M_GlobalTheory_MemLoc_FilPrincipal_eval__surj_f884991ac77a (n : ℕ) : Function.Surjective (AdicCompletion.evalₐ I n) := by sorry

alias «GlobalTheory».«MemLoc».«FilPrincipal».«evalₐ_surj» := P2M_GlobalTheory_MemLoc_FilPrincipal_eval__surj_f884991ac77a
