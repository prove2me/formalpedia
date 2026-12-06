-- Prove2me | Theorems.hex_e3.hex_2b.Thm_GlobalTheory_T_generated_subsheaf_quasicoherent
-- name    : GlobalTheory.T.generated_subsheaf_quasicoherent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:11:05.344168+00:00
-- url     : https://prove2.me/theorems/e32b5c56-28e4-5246-aaee-e38e005022aa
-- title:
--   T: generated subsheaf quasicoherent
-- statement:
--   The T construction uses the generated subsheaf quasicoherent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafQuasicoherentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafQuasicoherentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_42.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafQuasicoherent
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_43.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafQuasicoherentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generated_subsheaf_quasicoherent : ∀ {X : Scheme.{0}} {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB) {P : X.Modules}, P.IsQuasicoherent → ∀ (n : ℤ) (b : Γ(GlobalTheory.twistZ P H n, ⊤)), (genSub hH n b : X.Modules).IsQuasicoherent := by sorry
