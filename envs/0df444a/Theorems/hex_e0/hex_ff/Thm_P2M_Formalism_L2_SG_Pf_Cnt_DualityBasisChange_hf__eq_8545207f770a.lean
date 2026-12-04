-- Prove2me | Theorems.hex_e0.hex_ff.Thm_P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_hf__eq_8545207f770a
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_hf__eq_8545207f770a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:18:50.380024+00:00
-- url     : https://prove2.me/theorems/e0fff50b-cd14-5d92-a43f-53d9865704fc
-- title:
--   P2 M Formalism L2 SG Pf Cnt Duality Basis Change hf  eq 8545207f770a: P2 M Formalism L2 SG Pf Cnt Duality Basis Change hf  eq 8545207f770a
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt Duality Basis Change hf  eq 8545207f770a construction uses the P2 M Formalism L2 SG Pf Cnt Duality Basis Change hf  eq 8545207f770a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensFrame.lean#L367-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensFrame.lean#L367-L371

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}

theorem P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_hf__eq_8545207f770a (L : LocSp D M) (p : PlF D) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (b : Fin (D.R.rS + 1)) :
    L.bc p (F'.fl.fvec b) - L.bc p (F0.fvec b) = (D.s.atP p).ιE ((Lat.gS D : ℕ) : D.host.E) •
      L.bc p ((((Lat.gS D : ℕ) : D.host.E))⁻¹ • (F'.fl.fvec b - F0.fvec b)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«DualityBasisChange».«hf'_eq» := P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_hf__eq_8545207f770a
