-- Prove2me | Theorems.hex_e8.hex_7e.Thm_GlobalTheory_TrCopy_eq_smul_on_closure_span
-- name    : GlobalTheory.TrCopy.eq_smul_on_closure_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:05:35.641581+00:00
-- url     : https://prove2.me/theorems/e87e6d2b-a117-52fb-912e-2c8c8c35c40f
-- title:
--   Tr Copy: eq smul on closure span
-- statement:
--   The Tr Copy construction uses the eq smul on closure span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqBotOrEqOfStarProjectionEqSmul.lean#L42-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqBotOrEqOfStarProjectionEqSmul.lean#L42-L73

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_99.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwise
import Definitions.hex_4e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntertwinerOfInvariantPairingAdmissible
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_fa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixed
import Definitions.hex_19.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqBotOrEqOfStarProjectionEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.TrCopy

theorem GlobalTheory.TrCopy.eq_smul_on_closure_span {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Set H) (P : H →L[ℂ] H) (a : ℂ)
    (hP : ∀ v ∈ (Submodule.span ℂ s).topologicalClosure, P v ∈ (Submodule.span ℂ s).topologicalClosure)
    (h : ∀ u ∈ s, ∀ u' ∈ s, ⟪u', P u - a • u⟫_ℂ = 0) :
    ∀ v ∈ (Submodule.span ℂ s).topologicalClosure, P v = a • v := by sorry
