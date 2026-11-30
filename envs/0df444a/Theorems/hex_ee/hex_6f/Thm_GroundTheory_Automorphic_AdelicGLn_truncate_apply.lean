-- Prove2me | Theorems.hex_ee.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_truncate_apply
-- name    : GroundTheory.Automorphic.AdelicGLn.truncate_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:16.616489+00:00
-- url     : https://prove2.me/theorems/ee6fa705-cf2e-59bd-85aa-7315ee557b2a
-- title:
--   Adelic GLn: truncate apply
-- statement:
--   The Adelic GLn construction uses the truncate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L215-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L215-L217

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}
open Classical

theorem GroundTheory.Automorphic.AdelicGLn.truncate_apply (S : Finset (HeightOneSpectrum (𝓞 K))) (y : FiniteRestrictedGL K n)
    (v : HeightOneSpectrum (𝓞 K)) : truncate S y v = if v ∈ S then y v else 1 := by sorry
