-- Prove2me | Theorems.hex_fd.hex_fa.Thm_Formalism_FourierDecayAlt_P_GramProductIdentities_exp_le_one_add
-- name    : Formalism.FourierDecayAlt.P.GramProductIdentities.exp_le_one_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:44:12.471483+00:00
-- url     : https://prove2.me/theorems/fdfae985-e441-4e08-9bc4-c7365f003382
-- title:
--   Gram Product Identities: exp le one add
-- statement:
--   The Gram Product Identities construction uses the exp le one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GramProductIdentities.lean#L124-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GramProductIdentities.lean#L124-L140

import Definitions.hex_02.hex_b9.Def_Formalism_HermitianCurvature_PositionExpansionTopCoefficients
import Definitions.hex_e6.hex_99.Def_Lemmata_HermitianSesquilinear_ConjEqOfNonnegReal
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GramProductIdentities
open Finset Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem Formalism.FourierDecayAlt.P.GramProductIdentities.exp_le_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) : Real.exp (-2 * |x|) ≤ 1 + x := by sorry
