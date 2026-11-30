-- Prove2me | Theorems.hex_e1.hex_a6.Thm_P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_oev_smul__02e5931c52f2
-- name    : P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_oev_smul__02e5931c52f2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:58:00.904158+00:00
-- url     : https://prove2.me/theorems/e1a62c12-3f2e-5554-a8e5-7256610a75e5
-- title:
--   P2 M Formalism L2 SG Pf Nc X Int Witt Pf oev smul  02e5931c52f2: P2 M Formalism L2 SG Pf Nc X Int Witt Pf oev smul  02e5931c52f2
-- statement:
--   The P2 M Formalism L2 SG Pf Nc X Int Witt Pf oev smul  02e5931c52f2 construction uses the P2 M Formalism L2 SG Pf Nc X Int Witt Pf oev smul  02e5931c52f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittOEv.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittOEv.lean#L129-L131

import Mathlib
import Definitions.hex_38.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXKfOrb
import Definitions.hex_0a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittOEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittPf
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol NumberField IsDedekindDomain Filter
  Matrix Formalism.L2.SG.Pf.NcX.KfOrbPf
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_oev_smul__02e5931c52f2 {r : Fv F v} (hr : r ∈ v.adicCompletionIntegers F) {z : Fv F v ⊗[F] E}
    (hz : z ∈ OEv (E := E) v) : r • z ∈ OEv (E := E) v := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcX».«IntWittPf».«oev_smul'» := P2M_Formalism_L2_SG_Pf_NcX_IntWittPf_oev_smul__02e5931c52f2
