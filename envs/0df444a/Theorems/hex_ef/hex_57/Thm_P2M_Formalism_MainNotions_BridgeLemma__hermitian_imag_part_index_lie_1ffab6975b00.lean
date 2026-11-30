-- Prove2me | Theorems.hex_ef.hex_57.Thm_P2M_Formalism_MainNotions_BridgeLemma__hermitian_imag_part_index_lie_1ffab6975b00
-- name    : P2M_Formalism_MainNotions_BridgeLemma__hermitian_imag_part_index_lie_1ffab6975b00
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:22.868823+00:00
-- url     : https://prove2.me/theorems/ef578627-78d5-5f81-bd55-0c361fc97c0b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  hermitian imag part index lie 1ffab6975b00: P2 M Formalism Main Notions Bridge Lemma  hermitian imag part index lie 1ffab6975b00
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  hermitian imag part index lie 1ffab6975b00 construction uses the P2 M Formalism Main Notions Bridge Lemma  hermitian imag part index lie 1ffab6975b00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemma3.lean#L448-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemma3.lean#L448-L448

import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_MainNotions_BridgeLemma__hermitian_imag_part_index_lie_1ffab6975b00 (ab : cal_Ix k r) : inLie k r (hermitianImagPartUnit ab) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₃».«hermitian_imag_part_index_lie» := P2M_Formalism_MainNotions_BridgeLemma__hermitian_imag_part_index_lie_1ffab6975b00
