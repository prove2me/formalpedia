-- Prove2me | Theorems.hex_ff.hex_14.Thm_GlobalTheory_T_coherent_noetherian_maximal_subsheaf
-- name    : GlobalTheory.T.coherent_noetherian_maximal_subsheaf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:04:58.879052+00:00
-- url     : https://prove2.me/theorems/ff14ee3e-3859-5fe3-ad80-5c3149fe2d40
-- title:
--   T: coherent noetherian maximal subsheaf
-- statement:
--   The T construction uses the coherent noetherian maximal subsheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoherentNoetherianMaximalSubsheafStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoherentNoetherianMaximalSubsheafStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentNoetherianMaximalSubsheaf
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_31.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentNoetherianMaximalSubsheafStatement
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

theorem GlobalTheory.T.coherent_noetherian_maximal_subsheaf : ∀ {X : Scheme.{0}} [IsNoetherian X] {P : X.Modules}, IsCoherent P → ∀ F : Set (Subobject P), F.Nonempty → (∀ B ∈ F, (B : X.Modules).IsQuasicoherent) → ∃ M ∈ F, ∀ B ∈ F, M ≤ B → B = M := by sorry
