-- Prove2me | Theorems.hex_dc.hex_76.Thm_Formalism_FourierDecayAlt_P_S3x6_d_gram_entry
-- name    : Formalism.FourierDecayAlt.P.S3x6.d_gram_entry
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:23:55.849814+00:00
-- url     : https://prove2.me/theorems/dc762c3d-a4c7-4922-a289-bac2375a414d
-- title:
--   S3x6: d gram entry
-- statement:
--   The S3x6 construction uses the d gram entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L734-L739
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L734-L739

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
open Matrix Formalism.FourierDecayAlt.S3

theorem Formalism.FourierDecayAlt.P.S3x6.d_gram_entry {q : ℕ} (hσ : ∀ x, σ x = x ^ q) {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (J : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) α K) (Y : Matrix (Fin n) β K) (i : α) (j : β) :
    (fconj q X * J * Y) i j = hJ σ J (fun k => X k i) (fun k => Y k j) := by sorry
