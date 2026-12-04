-- Prove2me | Theorems.hex_ea.hex_e5.Thm_Formalism_FourierDecayAlt_P_PBG_lst_full
-- name    : Formalism.FourierDecayAlt.P.PBG.lst_full
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:43:42.026374+00:00
-- url     : https://prove2.me/theorems/eae510cb-26c6-5ec7-a30d-75e02dac7c3d
-- title:
--   PBG: lst full
-- statement:
--   The PBG construction uses the lst full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGDegW.lean#L262-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGDegW.lean#L262-L270

import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.PBG.lst_full (K : ℕ) (z : Fin K → ℝ) : Lst K K z = List.ofFn fun b => z (Fin.rev b) := by sorry
