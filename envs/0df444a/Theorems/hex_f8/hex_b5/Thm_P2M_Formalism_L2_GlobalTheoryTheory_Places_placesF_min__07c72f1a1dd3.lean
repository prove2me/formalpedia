-- Prove2me | Theorems.hex_f8.hex_b5.Thm_P2M_Formalism_L2_GlobalTheoryTheory_Places_placesF_min__07c72f1a1dd3
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_Places_placesF_min__07c72f1a1dd3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:30:55.947366+00:00
-- url     : https://prove2.me/theorems/f8b5c16c-a22d-5b19-8ce2-333fa6f3a35f
-- title:
--   P2 M Formalism L2 Global Theory Theory Places places F min  07c72f1a1dd3: P2 M Formalism L2 Global Theory Theory Places places F min  07c72f1a1dd3
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Places places F min  07c72f1a1dd3 construction uses the P2 M Formalism L2 Global Theory Theory Places places F min  07c72f1a1dd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PlacesMin.lean#L23-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PlacesMin.lean#L23-L120

import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Places
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.HN Formalism.LFunctionChainParameters

theorem P2M_Formalism_L2_GlobalTheoryTheory_Places_placesF_min__07c72f1a1dd3 {eps : ℝ} (Fm : FamP eps) (h26 : LocalQuadraticParts.LevelTFamily Fm) (hNC : Lnk.NuCommensF Fm) (hTu : TuSize Fm)
    (hRank : J.MuRank Fm) (lG : LinkG Fm) (lMu : LinkMu Fm) : Lnk.PlacesF Fm := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«Places».«placesF_min'» := P2M_Formalism_L2_GlobalTheoryTheory_Places_placesF_min__07c72f1a1dd3
