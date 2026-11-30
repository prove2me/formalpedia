-- Prove2me | Theorems.hex_ef.hex_02.Thm_GlobalTheory_CompanionTheory_StrongApproxSub_propSub
-- name    : GlobalTheory.CompanionTheory.StrongApproxSub.propSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:21:35.122566+00:00
-- url     : https://prove2.me/theorems/ef021e27-006c-56db-b71e-a57ad7291f31
-- title:
--   Strong Approx Sub: prop Sub
-- statement:
--   The Strong Approx Sub construction uses the prop Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemSupp.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemSupp.lean#L96-L99

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongApproxSub

theorem GlobalTheory.CompanionTheory.StrongApproxSub.propSub : Sa2.PropSub := by sorry
