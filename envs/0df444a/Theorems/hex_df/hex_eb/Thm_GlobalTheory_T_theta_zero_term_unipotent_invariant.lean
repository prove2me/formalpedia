-- Prove2me | Theorems.hex_df.hex_eb.Thm_GlobalTheory_T_theta_zero_term_unipotent_invariant
-- name    : GlobalTheory.T.theta_zero_term_unipotent_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:17:13.188888+00:00
-- url     : https://prove2.me/theorems/dfeb8f36-6c02-57f2-a5d7-54251d59147f
-- title:
--   T: theta zero term unipotent invariant
-- statement:
--   The T construction uses the theta zero term unipotent invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaZeroTermUnipotentInvariantStatement.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaZeroTermUnipotentInvariantStatement.lean#L15-L17

import Mathlib
import Definitions.hex_21.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermUnipotentInvariant
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_84.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermUnipotentInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_zero_term_unipotent_invariant : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (n : ℤ) (t : ℝ)
  (M : ∀ v : Pl, LM c v), AdmM M → ∀ (x : 𝔸[ℚ]) (g : G2), thT n t M (uni2 x * g) 0 = thT n t M g 0 := by sorry
