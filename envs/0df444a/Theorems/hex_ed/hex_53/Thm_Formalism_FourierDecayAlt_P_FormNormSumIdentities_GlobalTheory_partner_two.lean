-- Prove2me | Theorems.hex_ed.hex_53.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_GlobalTheory_partner_two
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.GlobalTheory.partner_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:26.2634+00:00
-- url     : https://prove2.me/theorems/ed53f2fe-0a35-5245-aedf-322b75972924
-- title:
--   Global Theory: partner two
-- statement:
--   The Global Theory construction uses the partner two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceOrbitalBlock.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceOrbitalBlock.lean#L85-L96

import Definitions.hex_8d.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOmBlock
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Definitions.hex_7a.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceOrbitalBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities Formalism.FourierDecayAlt.P.FormNormSumIdentities.GlobalTheory
open Formalism.FourierDecayAlt.P.PBJ

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.GlobalTheory.partner_two (h : C.LPt) (n : ℕ) (t c : ℂ) (a : ℕ) (ha : a < D.ptSize h + (n + 1 + 1)) :
    D.ptPartner (h ++ [(n + 1, t), (1, c)]) a =
      if a < D.ptSize h then D.ptPartner h a else if a < D.ptSize h + (n + 1) then D.ptSize h + (n - (a - D.ptSize h))
        else a := by sorry
