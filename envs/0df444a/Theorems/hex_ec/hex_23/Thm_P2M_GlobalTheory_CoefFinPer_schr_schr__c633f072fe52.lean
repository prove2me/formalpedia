-- Prove2me | Theorems.hex_ec.hex_23.Thm_P2M_GlobalTheory_CoefFinPer_schr_schr__c633f072fe52
-- name    : P2M_GlobalTheory_CoefFinPer_schr_schr__c633f072fe52
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:51:42.935432+00:00
-- url     : https://prove2.me/theorems/ec23e7ac-b914-5b7f-b8fe-f2d7c9c9e0a8
-- title:
--   P2 M Global Theory Coef Fin Per schr schr  c633f072fe52: P2 M Global Theory Coef Fin Per schr schr  c633f072fe52
-- statement:
--   The P2 M Global Theory Coef Fin Per schr schr  c633f072fe52 construction uses the P2 M Global Theory Coef Fin Per schr schr  c633f072fe52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupport.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFourierOpenSubgroupSupport.lean#L11-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_59.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSupportBoundedDenominators
import Definitions.hex_fa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierOpenSubgroupSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory GlobalTheory.CoefFinPer

theorem P2M_GlobalTheory_CoefFinPer_schr_schr__c633f072fe52 {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ : Type} [Fintype κ]
    (w w' : (κ → R) × (κ → R)) (φ : (κ → R) → ℂ) :
    GlobalTheory.WeilM.schr ψ w (GlobalTheory.WeilM.schr ψ w' φ) =
      ψ (⅟(2 : R) * (w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2)) • GlobalTheory.WeilM.schr ψ (w + w') φ := by sorry

alias «GlobalTheory».«CoefFinPer».«schr_schr'» := P2M_GlobalTheory_CoefFinPer_schr_schr__c633f072fe52
