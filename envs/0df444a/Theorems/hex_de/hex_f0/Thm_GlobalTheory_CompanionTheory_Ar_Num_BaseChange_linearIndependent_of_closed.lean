-- Prove2me | Theorems.hex_de.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_linearIndependent_of_closed
-- name    : GlobalTheory.CompanionTheory.Ar.Num.BaseChange.linearIndependent_of_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:32.12896+00:00
-- url     : https://prove2.me/theorems/def0188d-e549-5e69-86a3-fd6855e87cd9
-- title:
--   Base Change: linear Independent of closed
-- statement:
--   The Base Change construction uses the linear Independent of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelOverDvrExtension.lean#L44-L53

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
open scoped IntermediateField

theorem GlobalTheory.CompanionTheory.Ar.Num.BaseChange.linearIndependent_of_closed {F Ω L : Type} [Field F] [CharZero F] [Field Ω] [Field L]
    [Algebra F Ω] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L]
    (h : ∀ a : Ω, IsAlgebraic F a → a ∈ Set.range (algebraMap F Ω))
    {ι : Type} {e : ι → L} (he : ∀ i, IsAlgebraic F (e i)) (hli : LinearIndependent F e) :
    LinearIndependent Ω e := by sorry
