-- Prove2me | Theorems.hex_fe.hex_69.Thm_Formalism_L2_SG_TypedSets_mem_typSet
-- name    : Formalism.L2.SG.TypedSets.mem_typSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:52:08.046603+00:00
-- url     : https://prove2.me/theorems/fe698437-d0ec-40d1-8e57-22cb19b4e122
-- title:
--   Typed Sets: mem typ Set
-- statement:
--   The Typed Sets construction uses the mem typ Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/MassDataInst.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/MassDataInst.lean#L37-L41

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TypedSets
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Classical
variable (F : Type) [Field F] [NumberField F]

theorem Formalism.L2.SG.TypedSets.mem_typSet (g1 g2 : ℕ) (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ typSet F g1 g2 ↔ IsTyped F g1 g2 v := by sorry
