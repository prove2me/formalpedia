-- Prove2me | Theorems.hex_fd.hex_99.Thm_GlobalTheory_CongOpenSmall_coe_one_apply
-- name    : GlobalTheory.CongOpenSmall.coe_one_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:12:16.956499+00:00
-- url     : https://prove2.me/theorems/fd99f635-985a-5d37-9ed7-bfce6b017698
-- title:
--   Cong Open Small: coe one apply
-- statement:
--   The Cong Open Small construction uses the coe one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L33-L36

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
variable {w a}

theorem GlobalTheory.CongOpenSmall.coe_one_apply (i j : Fin a) :
    (((1 : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E)) i j : w.adicCompletionIntegers E) :
      w.adicCompletion E) = (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j := by sorry
