-- Prove2me | Theorems.hex_f8.hex_e3.Thm_GlobalTheory_T_dual_change_of_variables_identities
-- name    : GlobalTheory.T.dual_change_of_variables_identities
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:28.196387+00:00
-- url     : https://prove2.me/theorems/f8e35b8e-f729-55f8-8128-c262e3e8f9ce
-- title:
--   T: dual change of variables identities
-- statement:
--   The T construction uses the dual change of variables identities property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualChangeOfVariablesIdentitiesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualChangeOfVariablesIdentitiesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentities
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d2.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentitiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dual_change_of_variables_identities : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (W₀ : GL (Fin 2) F → ℂ) (h z : GL (Fin 2) F) (s : ℂ), e2r (h * (tinv z⁻¹ * w2 * h)⁻¹) = (z⁻¹ : GL (Fin 2) F).val *ᵥ e1 ∧ dW2 W₀ (h * (tinv z⁻¹ * w2 * h)⁻¹) = W₀ z ∧ mp (GeneralLinearGroup.det (tinv z⁻¹ * w2 * h)) s = mp (GeneralLinearGroup.det z) s * mp (GeneralLinearGroup.det h) s := by sorry
