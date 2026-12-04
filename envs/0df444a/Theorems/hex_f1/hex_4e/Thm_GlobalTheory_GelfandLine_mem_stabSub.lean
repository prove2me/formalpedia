-- Prove2me | Theorems.hex_f1.hex_4e.Thm_GlobalTheory_GelfandLine_mem_stabSub
-- name    : GlobalTheory.GelfandLine.mem_stabSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:16:09.07991+00:00
-- url     : https://prove2.me/theorems/f14e5151-be71-5f8e-b4dc-ad2fbb50b33e
-- title:
--   Gelfand Line: mem stab Sub
-- statement:
--   The Gelfand Line construction uses the mem stab Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GelfandPairSphericalVectorUnique.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GelfandPairSphericalVectorUnique.lean#L36-L36

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_c5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOperatorsCommOfAntiInvolution
import Definitions.hex_16.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsIrreducibleIff
import Definitions.hex_01.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsMore
import Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandPairSphericalVectorUnique
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult
open GlobalTheory.PRep (IsAdmissible fixed)
noncomputable section
open GlobalTheory GlobalTheory.GelfandLine
variable {G : Type} [Group G]

theorem GlobalTheory.GelfandLine.mem_stabSub {K : Subgroup G} {g h : G} : h ∈ stabSub K g ↔ h ∈ K ∧ g⁻¹ * h * g ∈ K := by sorry
