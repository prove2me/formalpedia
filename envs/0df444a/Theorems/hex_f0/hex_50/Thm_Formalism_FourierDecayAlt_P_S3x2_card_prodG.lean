-- Prove2me | Theorems.hex_f0.hex_50.Thm_Formalism_FourierDecayAlt_P_S3x2_card_prodG
-- name    : Formalism.FourierDecayAlt.P.S3x2.card_prodG
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:42:12.673984+00:00
-- url     : https://prove2.me/theorems/f05086bc-9c07-4b16-aad7-b2fa07fe6866
-- title:
--   S3x2: card prod G
-- statement:
--   The S3x2 construction uses the card prod G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ReductionSurjective.lean#L128-L138

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_40.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReductionSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x2
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.S3
variable {G : Type} [Group G]

theorem Formalism.FourierDecayAlt.P.S3x2.card_prodG (N H : Subgroup G) (hnorm : ∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N)
    (hd : Disjoint N H) : Nat.card (prodG N H hnorm) = Nat.card N * Nat.card H := by sorry
