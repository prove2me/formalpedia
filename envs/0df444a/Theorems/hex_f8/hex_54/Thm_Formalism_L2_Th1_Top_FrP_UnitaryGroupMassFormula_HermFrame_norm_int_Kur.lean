-- Prove2me | Theorems.hex_f8.hex_54.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_norm_int_Kur
-- name    : Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.norm_int_Kur
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:31:41.356889+00:00
-- url     : https://prove2.me/theorems/f8547bdd-d91f-51d3-8ec1-bf5517eda0eb
-- title:
--   Herm Frame: norm int Kur
-- statement:
--   The Herm Frame construction uses the norm int Kur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/NormIntKur.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/UniformGaussModels/OrthogonalGaussModels/HermitianBlockFrames/NormIntKur.lean#L9-L21

import Definitions.hex_69.hex_20.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_DeltaMem
import Definitions.hex_f0.hex_ce.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_NormIntKur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP

theorem Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.norm_int_Kur (l : ℕ) [Fact l.Prime] (z : ℤ) (hz : ¬ (l : ℤ) ∣ z) : ‖((z : ℤ) : MaximalUnramifiedExtension l)‖ = 1 := by sorry
