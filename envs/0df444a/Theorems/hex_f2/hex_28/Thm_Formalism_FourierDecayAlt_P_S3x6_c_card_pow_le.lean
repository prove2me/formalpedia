-- Prove2me | Theorems.hex_f2.hex_28.Thm_Formalism_FourierDecayAlt_P_S3x6_c_card_pow_le
-- name    : Formalism.FourierDecayAlt.P.S3x6.c_card_pow_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:23:38.940811+00:00
-- url     : https://prove2.me/theorems/f228f6bc-dd18-48b7-9f80-4d9d0600d480
-- title:
--   S3x6: c card pow le
-- statement:
--   The S3x6 construction uses the c card pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L522-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L522-L530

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

theorem Formalism.FourierDecayAlt.P.S3x6.c_card_pow_le [DecidableEq K] (n : ℕ) (hn : 0 < n) (a : K) :
    (univ.filter (fun x : K => x ^ n = a)).card ≤ n := by sorry
