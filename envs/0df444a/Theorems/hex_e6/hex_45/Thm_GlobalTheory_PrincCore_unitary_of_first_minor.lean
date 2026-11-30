-- Prove2me | Theorems.hex_e6.hex_45.Thm_GlobalTheory_PrincCore_unitary_of_first_minor
-- name    : GlobalTheory.PrincCore.unitary_of_first_minor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:08.335772+00:00
-- url     : https://prove2.me/theorems/e64526b1-fa37-5489-990b-8881ea83383f
-- title:
--   Princ Core: unitary of first minor
-- statement:
--   The Princ Core construction uses the unitary of first minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CoreArithmeticGroupContainsPrincipalCongruence.lean#L20-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CoreArithmeticGroupContainsPrincipalCongruence.lean#L20-L49

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_12.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnfGroupContainsCongruenceUptoRootsOfUnity
import Definitions.hex_c6.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RootOfUnityEqOneOfConjCongruence
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfEventuallyDotProductStarEqZero
import Definitions.hex_78.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslateStatement
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_b8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoreArithmeticGroupContainsPrincipalCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.PrincCore

theorem GlobalTheory.PrincCore.unitary_of_first_minor {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (hr : 0 < r)
    (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (hG : ∀ a b, cc (G a b) = G b a)
    (J x₀ : Matrix (Fin r) (Fin r) ℂ) (hJ : J.IsHermitian) (hd : J.det ≠ 0)
    (h : ∀ u : Matrix (Fin r) (Fin r) ℂ, (u.map (starRingEnd ℂ))ᵀ * J * u = J →
      ‖lminor (gram τ G (u * x₀)) ⟨1, by omega⟩‖ = 1)
    (w : Matrix (Fin r) (Fin r) ℂ) (hw : wᵀ * G.map τ * w.map (starRingEnd ℂ) = G.map τ) :
    (w.map (starRingEnd ℂ))ᵀ * J * w = J := by sorry
