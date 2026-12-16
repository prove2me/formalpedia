-- Prove2me | Theorems.hex_ec.hex_92.Thm_GlobalTheory_CompanionTheory_SkewSpec_aeval_intertwine
-- name    : GlobalTheory.CompanionTheory.SkewSpec.aeval_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:38:50.43293+00:00
-- url     : https://prove2.me/theorems/ec927ab4-6505-5345-95ac-4c0163bb2136
-- title:
--   Skew Spec: aeval intertwine
-- statement:
--   The Skew Spec construction uses the aeval intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOperatorBoundedByPolynomialRoots.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOperatorBoundedByPolynomialRoots.lean#L10-L21

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_8d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOperatorBoundedByPolynomialRoots
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_f7.hex_f8.Thm_GlobalTheory_UnitaryDoubleCoset_aeval_intertwine
import Theorems.hex_b9.hex_f8.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewSpec

theorem GlobalTheory.CompanionTheory.SkewSpec.aeval_intertwine {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (SA : Module.End ℂ A) (SB : Module.End ℂ B)
    (h : ∀ v, f (SA v) = SB (f v)) (p : Polynomial ℂ) (v : A) :
    f (Polynomial.aeval SA p v) = Polynomial.aeval SB p (f v) := by sorry
