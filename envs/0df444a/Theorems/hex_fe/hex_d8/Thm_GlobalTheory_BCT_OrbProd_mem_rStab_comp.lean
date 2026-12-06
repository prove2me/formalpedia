-- Prove2me | Theorems.hex_fe.hex_d8.Thm_GlobalTheory_BCT_OrbProd_mem_rStab_comp
-- name    : GlobalTheory.BCT.OrbProd.mem_rStab_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:46:52.70721+00:00
-- url     : https://prove2.me/theorems/fed8a9b1-403f-5860-9b00-961d1e68b6a6
-- title:
--   Orb Prod: mem r Stab comp
-- statement:
--   The Orb Prod construction uses the mem r Stab comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L134-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L134-L143

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbProd

theorem GlobalTheory.BCT.OrbProd.mem_rStab_comp {H H' : Type} [Group H] [Group H'] (e : H ≃* H') (u : H' → ℂ) (k : H) :
    k ∈ rStab (u ∘ e) ↔ e k ∈ rStab u := by sorry
