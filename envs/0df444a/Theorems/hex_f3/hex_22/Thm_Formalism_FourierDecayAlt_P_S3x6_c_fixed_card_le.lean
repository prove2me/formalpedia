-- Prove2me | Theorems.hex_f3.hex_22.Thm_Formalism_FourierDecayAlt_P_S3x6_c_fixed_card_le
-- name    : Formalism.FourierDecayAlt.P.S3x6.c_fixed_card_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:47:23.370883+00:00
-- url     : https://prove2.me/theorems/f3223f22-1496-4fe6-a470-64a7cb3ec83a
-- title:
--   S3x6: c fixed card le
-- statement:
--   The S3x6 construction uses the c fixed card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L578-L595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L578-L595

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_43.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictOrthogonalComplementNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x6
open Module
variable {K : Type} [Field K] {σ : K →+* K}
open Finset
variable (K : Type) [Field K] [Fintype K] (q : ℕ)

theorem Formalism.FourierDecayAlt.P.S3x6.c_fixed_card_le [DecidableEq K] (hq : Fintype.card K = q ^ 2) :
    (univ.filter (fun x : K => x ^ q = x)).card ≤ q := by sorry
