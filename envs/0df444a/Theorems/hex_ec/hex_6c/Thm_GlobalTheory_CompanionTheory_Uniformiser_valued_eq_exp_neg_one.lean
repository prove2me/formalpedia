-- Prove2me | Theorems.hex_ec.hex_6c.Thm_GlobalTheory_CompanionTheory_Uniformiser_valued_eq_exp_neg_one
-- name    : GlobalTheory.CompanionTheory.Uniformiser.valued_eq_exp_neg_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:15:41.845565+00:00
-- url     : https://prove2.me/theorems/ec6ce255-f46f-501e-97b7-2395431a1be5
-- title:
--   Uniformiser: valued eq exp neg one
-- statement:
--   The Uniformiser construction uses the valued eq exp neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerRatioValuationZero.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerRatioValuationZero.lean#L11-L27

import Mathlib
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_17.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerRatioValuationZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Uniformiser

theorem GlobalTheory.CompanionTheory.Uniformiser.valued_eq_exp_neg_one {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (h1 : a ∈ v.asIdeal) (h2 : a ∉ v.asIdeal ^ 2) :
    Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = WithZero.exp (-1 : ℤ) := by sorry
