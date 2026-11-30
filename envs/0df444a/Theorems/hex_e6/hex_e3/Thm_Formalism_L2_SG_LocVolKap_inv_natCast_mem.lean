-- Prove2me | Theorems.hex_e6.hex_e3.Thm_Formalism_L2_SG_LocVolKap_inv_natCast_mem
-- name    : Formalism.L2.SG.LocVolKap.inv_natCast_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:38.773524+00:00
-- url     : https://prove2.me/theorems/e6e3f94b-1223-5eef-9c26-c67f6044e5fd
-- title:
--   Loc Vol Kap: inv nat Cast mem
-- statement:
--   The Loc Vol Kap construction uses the inv nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocVolKap.lean#L54-L68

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.SG.LocVolKap.inv_natCast_mem (c : ℕ) (hc : (c : 𝓞 F) ∉ v.asIdeal) :
    (c : Fv F v)⁻¹ ∈ v.adicCompletionIntegers F ∧ (c : Fv F v) ≠ 0 := by sorry
