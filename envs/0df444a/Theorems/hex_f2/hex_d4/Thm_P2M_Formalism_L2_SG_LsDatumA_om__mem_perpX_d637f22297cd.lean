-- Prove2me | Theorems.hex_f2.hex_d4.Thm_P2M_Formalism_L2_SG_LsDatumA_om__mem_perpX_d637f22297cd
-- name    : P2M_Formalism_L2_SG_LsDatumA_om__mem_perpX_d637f22297cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:21:37.137542+00:00
-- url     : https://prove2.me/theorems/f2d4447c-64e7-5a96-b9b5-6e8fd981633b
-- title:
--   P2 M Formalism L2 SG Ls Datum A om  mem perp X d637f22297cd: P2 M Formalism L2 SG Ls Datum A om  mem perp X d637f22297cd
-- statement:
--   The P2 M Formalism L2 SG Ls Datum A om  mem perp X d637f22297cd construction uses the P2 M Formalism L2 SG Ls Datum A om  mem perp X d637f22297cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACorr.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LsDatumACorr.lean#L53-L62

import Mathlib
import Definitions.hex_ca.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAInj
import Definitions.hex_1d.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACorr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) {r : ℕ}

theorem P2M_Formalism_L2_SG_LsDatumA_om__mem_perpX_d637f22297cd (f f' : Fin (r + 1) → V) : H.om' f f' ∈ H.perp (H.X f) := by sorry

alias «Formalism».«L2».«SG».«LsDatumA».«om'_mem_perpX» := P2M_Formalism_L2_SG_LsDatumA_om__mem_perpX_d637f22297cd
