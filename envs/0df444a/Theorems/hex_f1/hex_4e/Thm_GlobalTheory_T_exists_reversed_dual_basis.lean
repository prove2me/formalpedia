-- Prove2me | Theorems.hex_f1.hex_4e.Thm_GlobalTheory_T_exists_reversed_dual_basis
-- name    : GlobalTheory.T.exists_reversed_dual_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:11:22.023682+00:00
-- url     : https://prove2.me/theorems/f14e9b21-2d0b-54e3-9247-524a8c0854ca
-- title:
--   T: exists reversed dual basis
-- statement:
--   The T construction uses the exists reversed dual basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsReversedDualBasisStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsReversedDualBasisStatement.lean#L10-L12

import Mathlib
import Definitions.hex_77.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsReversedDualBasis
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_43.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsReversedDualBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_reversed_dual_basis : ∀ (Ω : Type) [Field Ω] (r : ℕ) (w : Module.Basis (Fin r) Ω (Fin r → Ω)),
    ∃ v : Module.Basis (Fin r) Ω (Fin r → Ω), ∀ i j, w i ⬝ᵥ v j = if i = j.rev then 1 else 0 := by sorry
