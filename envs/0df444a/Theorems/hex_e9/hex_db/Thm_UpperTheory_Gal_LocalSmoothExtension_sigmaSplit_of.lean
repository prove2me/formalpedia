-- Prove2me | Theorems.hex_e9.hex_db.Thm_UpperTheory_Gal_LocalSmoothExtension_sigmaSplit_of
-- name    : UpperTheory.Gal.LocalSmoothExtension.sigmaSplit_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:37.143741+00:00
-- url     : https://prove2.me/theorems/e9dbadc0-9cd2-5eff-8e2d-b32ce4179638
-- title:
--   Local Smooth Extension: sigma Split of
-- statement:
--   The Local Smooth Extension construction uses the sigma Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PSigmaSplit.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PSigmaSplit.lean#L10-L49

import Mathlib
import Definitions.hex_9b.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_SigmaSplit
import Definitions.hex_54.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PSigmaSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.LocalSmoothExtension
open AlgebraicGeometry CategoryTheory Limits

theorem UpperTheory.Gal.LocalSmoothExtension.sigmaSplit_of :
    SigmaFEt → UpperTheory.Gal.G3.SplitsPts → UpperTheory.Gal.G3.PtsOfSplits → SigmaSplit := by sorry
