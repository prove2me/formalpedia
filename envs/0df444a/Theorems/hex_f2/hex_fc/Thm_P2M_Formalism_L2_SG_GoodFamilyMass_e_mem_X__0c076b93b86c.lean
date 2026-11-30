-- Prove2me | Theorems.hex_f2.hex_fc.Thm_P2M_Formalism_L2_SG_GoodFamilyMass_e_mem_X__0c076b93b86c
-- name    : P2M_Formalism_L2_SG_GoodFamilyMass_e_mem_X__0c076b93b86c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:42.522237+00:00
-- url     : https://prove2.me/theorems/f2fcb62e-cb0f-57ed-9b2c-fb38a546d857
-- title:
--   P2 M Formalism L2 SG Good Family Mass e mem X  0c076b93b86c: P2 M Formalism L2 SG Good Family Mass e mem X  0c076b93b86c
-- statement:
--   The P2 M Formalism L2 SG Good Family Mass e mem X  0c076b93b86c construction uses the P2 M Formalism L2 SG Good Family Mass e mem X  0c076b93b86c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L233-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L233-L233

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)

theorem P2M_Formalism_L2_SG_GoodFamilyMass_e_mem_X__0c076b93b86c (a : Fin r) : Fr.e a ∈ H.X Fr.f := by sorry

alias «Formalism».«L2».«SG».«GoodFamilyMass».«e_mem_X'» := P2M_Formalism_L2_SG_GoodFamilyMass_e_mem_X__0c076b93b86c
