-- Prove2me | Theorems.hex_f1.hex_15.Thm_Formalism_FourierDecayAlt_P_TBBx5_isExt_self
-- name    : Formalism.FourierDecayAlt.P.TBBx5.isExt_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:43:43.049075+00:00
-- url     : https://prove2.me/theorems/f115a426-71d3-5f80-8de9-9bd79852e196
-- title:
--   TBBx5: is Ext self
-- statement:
--   The TBBx5 construction uses the is Ext self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OnePointBasisFundamentalDomainVolume.lean#L131-L132

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_c9.hex_e7.Thm_Formalism_FourierDecayAlt_P_TBBx1_isExt_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.TBBx5.isExt_self (P : M.Par) (l0 : ℕ) (Y : Finset ℝ) (N m : ℕ) (w : List C.Letter) (hw : TBB.AdmW P l0 Y w)
    (hN : w.length ≤ N) : TBB.IsExt P l0 Y N m w w := by sorry
