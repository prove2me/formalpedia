-- Prove2me | Theorems.hex_ee.hex_6e.Thm_P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_localLattice_span__3378a59170dd
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_localLattice_span__3378a59170dd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:18:54.349317+00:00
-- url     : https://prove2.me/theorems/ee6e271f-803a-5e5e-b460-a62d9e3deef5
-- title:
--   P2 M Formalism L2 SG Pf Cnt Duality Basis Change local Lattice span  3378a59170dd: P2 M Formalism L2 SG Pf Cnt Duality Basis Change local Lattice span  3378a59170dd
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt Duality Basis Change local Lattice span  3378a59170dd construction uses the P2 M Formalism L2 SG Pf Cnt Duality Basis Change local Lattice span  3378a59170dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensFrame.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/DensFrame.lean#L31-L48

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

theorem P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_localLattice_span__3378a59170dd (hA : ∀ p, Agree δ M p) (L : LocSp D M) (p : PlF D) (S : Set (VS D).V) :
    lattice₂ L p (Submodule.span (𝓞 D.host.E) S) = Submodule.span (M p).L.O (L.bc p '' S) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«DualityBasisChange».«localLattice_span₂» := P2M_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_localLattice_span__3378a59170dd
