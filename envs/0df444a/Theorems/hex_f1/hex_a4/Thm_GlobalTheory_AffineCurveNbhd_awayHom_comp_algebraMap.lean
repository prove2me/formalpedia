-- Prove2me | Theorems.hex_f1.hex_a4.Thm_GlobalTheory_AffineCurveNbhd_awayHom_comp_algebraMap
-- name    : GlobalTheory.AffineCurveNbhd.awayHom_comp_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:38:07.190107+00:00
-- url     : https://prove2.me/theorems/f1a4fabc-f60d-4074-9499-cb42829b09f7
-- title:
--   Affine Curve Nbhd: away Hom comp algebra Map
-- statement:
--   The Affine Curve Nbhd construction uses the away Hom comp algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayHomCompAlgebraMap.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayHomCompAlgebraMap.lean#L21-L24

import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AffineCurveNbhd

theorem GlobalTheory.AffineCurveNbhd.awayHom_comp_algebraMap {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] [Algebra A A']
    [Algebra A A''] (φ : A' →ₐ[A] A'') (f : A) :
    (awayHom φ f).comp (algebraMap A' _) = (algebraMap A'' _).comp φ.toRingHom := by sorry
