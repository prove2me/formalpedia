-- Prove2me | Theorems.hex_f0.hex_85.Thm_GlobalTheory_T_tameIwahoriTorusCharVector_of_parahoricDetCharVector
-- name    : GlobalTheory.T.tameIwahoriTorusCharVector_of_parahoricDetCharVector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:50:50.30599+00:00
-- url     : https://prove2.me/theorems/f085485e-d211-5a9c-a7bd-338a87884a17
-- title:
--   T: tame Iwahori Torus Char Vector of parahoric Det Char Vector
-- statement:
--   The T construction uses the tame Iwahori Torus Char Vector of parahoric Det Char Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriTorusCharVectorOfParahoricDetCharVectStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriTorusCharVectorOfParahoricDetCharVectStatement.lean#L9-L10

import Mathlib
import Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriTorusCharVectorOfParahoricDetCharVect
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_b7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriTorusCharVectorOfParahoricDetCharVectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tameIwahoriTorusCharVector_of_parahoricDetCharVector : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (χ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (r + t)) k) V) (v : V), IsTame χ → IsParahoricVec χ π v → IsIwVec (Fin.append (fun _ : Fin r => (1 : kˣ →* ℂˣ)) (fun _ : Fin t => χ)) π v := by sorry
