-- Prove2me | Theorems.hex_ec.hex_6c.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_mu_e
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.mu_e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:37:39.279822+00:00
-- url     : https://prove2.me/theorems/ec6c9f52-557f-528d-b40e-5dc6bdfd31e9
-- title:
--   Split Coefficient Components: mu e
-- statement:
--   The Split Coefficient Components construction uses the mu e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MulVecInj.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MulVecInj.lean#L59-L67

import Mathlib
import Definitions.hex_08.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLift
import Definitions.hex_75.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MulVecInj
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  (M : Formalism.MainNotions.S.Loc.Model F E) {m : ℕ}

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.mu_e (Z : M.Mat (m + 1)) :
    mu M Z (Pi.single (Fin.last m) 1) = (Z.Z.map M.R.subtype)⁻¹ (Fin.last m) (Fin.last m) := by sorry
