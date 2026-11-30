-- Prove2me | Theorems.hex_e5.hex_12.Thm_GlobalTheory_Mem_PeriodTie_quartic_discr
-- name    : GlobalTheory.Mem.PeriodTie.quartic_discr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:45.426133+00:00
-- url     : https://prove2.me/theorems/e512a730-7902-549f-ad7e-0318700a976c
-- title:
--   Period Tie: quartic discr
-- statement:
--   The Period Tie construction uses the quartic discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L76-L84

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint

theorem GlobalTheory.Mem.PeriodTie.quartic_discr {G T x y : ℂ} (hx : 3 * x ^ 4 - 3 / 2 * G * x ^ 2 - 3 * T * x - G ^ 2 / 16 = 0)
    (hy : 3 * y ^ 4 - 3 / 2 * G * y ^ 2 - 3 * T * y - G ^ 2 / 16 = 0) (hxy : x ≠ y) :
    (G - 3 * (x + y) ^ 2) ^ 3 = G ^ 3 - 27 * T ^ 2 := by sorry
