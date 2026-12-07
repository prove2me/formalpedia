-- Prove2me | Theorems.hex_f6.hex_0a.Thm_GlobalTheory_CompanionTheory_FexTheta_ZeroTerm_theta_zero_term_unipotent_invariant_adelic
-- name    : GlobalTheory.CompanionTheory.FexTheta.ZeroTerm.theta_zero_term_unipotent_invariant_adelic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:47.106718+00:00
-- url     : https://prove2.me/theorems/f60a4d2b-bf12-5dbf-86de-f4ccca82b987
-- title:
--   Zero Term: theta zero term unipotent invariant adelic
-- statement:
--   The Zero Term construction uses the theta zero term unipotent invariant adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaZeroTermUnipotentInvariant.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaZeroTermUnipotentInvariant.lean#L17-L32

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaUnipotentInvariance
import Definitions.hex_21.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaZeroTermUnipotentInvariant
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.ZeroTerm

theorem GlobalTheory.CompanionTheory.FexTheta.ZeroTerm.theta_zero_term_unipotent_invariant_adelic : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (c : HeckeCharacter K) (n : ℤ) (t : ℝ)
    (M : ∀ v : Pl, LM c v), AdmM M → ∀ (x : 𝔸[ℚ]) (g : G2), thT n t M (uni2 x * g) 0 = thT n t M g 0 := by sorry
