-- Prove2me | Theorems.hex_f6.hex_12.Thm_Formalism_L2_SG_GoodFamilyMass_lset_LamStd
-- name    : Formalism.L2.SG.GoodFamilyMass.lset_LamStd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:42.67463+00:00
-- url     : https://prove2.me/theorems/f612ba89-8049-5f6c-82cc-9f4daad1de6d
-- title:
--   Good Family Mass: lset Lam Std
-- statement:
--   The Good Family Mass construction uses the lset Lam Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L306-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L306-L376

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

theorem Formalism.L2.SG.GoodFamilyMass.lset_LamStd (L : Submodule M.L.O (H.Wb Fr.f)) (w : H.Wb Fr.f) :
    w ∈ L ↔ w ∈ H.Lset (Fr.LamStd L) Fr.f := by sorry
