-- Prove2me | Theorems.hex_ff.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBF_blockMulVec_one_letter
-- name    : Formalism.FourierDecayAlt.P.PBF.blockMulVec_one_letter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:21:51.712221+00:00
-- url     : https://prove2.me/theorems/ffaa36d6-c3ab-5473-91b7-3e0e9d9b9825
-- title:
--   PBF: block Mul Vec one letter
-- statement:
--   The PBF construction uses the block Mul Vec one letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SesquilinearLevelZeroPairing.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SesquilinearLevelZeroPairing.lean#L61-L68

import Definitions.hex_a3.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairLevZeroIndep
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_0f.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SesquilinearLevelZeroPairing
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.PBF.blockMulVec_one_letter (QQ : ℂ → M2 (Q.Pr V)) (s0 : S) (Y : ℂ) (i j : Fin 2) (Φ : V) :
    actP (RRw QQ [(⟨true, s0, Y⟩ : Letter ℂ S)]) (Pi.single (eS s0 j) Φ) (eS s0 i) = (QQ Y i j).1 Φ := by sorry
