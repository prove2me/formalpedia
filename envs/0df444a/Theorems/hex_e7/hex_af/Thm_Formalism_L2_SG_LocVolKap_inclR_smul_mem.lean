-- Prove2me | Theorems.hex_e7.hex_af.Thm_Formalism_L2_SG_LocVolKap_inclR_smul_mem
-- name    : Formalism.L2.SG.LocVolKap.inclR_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:34.144435+00:00
-- url     : https://prove2.me/theorems/e7af4714-cdea-5c6a-9569-c29cb510cb86
-- title:
--   Loc Vol Kap: incl R smul mem
-- statement:
--   The Loc Vol Kap construction uses the incl R smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L171-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L171-L193

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))

theorem Formalism.L2.SG.LocVolKap.inclR_smul_mem (o : 𝓞 I.E) (y : Fin I.n → Fv I.F v ⊗[I.F] I.E)
    (hy : y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E))) :
    inclR (F := I.F) (Fv I.F v) (o : I.E) • y ∈ latLoc (E := I.E) v (I.L : Set (Fin I.n → I.E)) := by sorry
