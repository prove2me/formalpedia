-- Prove2me | Theorems.hex_fc.hex_3e.Thm_GlobalTheory_Mem_IdxFin_jw_finite
-- name    : GlobalTheory.Mem.IdxFin.jw_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:17:31.054505+00:00
-- url     : https://prove2.me/theorems/fc3e4d9e-e08d-5aca-b6ff-264985e65273
-- title:
--   Idx Fin: jw finite
-- statement:
--   The Idx Fin construction uses the jw finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdxVanishOffFinite.lean#L135-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdxVanishOffFinite.lean#L135-L183

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_26.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdxVanishOffFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.IdxFin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain

theorem GlobalTheory.Mem.IdxFin.jw_finite {D : D7} (j : ℕ) (hfg : (Idx.TjL D D.what₂.mu0 j).FG) :
    {w | Idx.jwIdx D D.what₂.mu0 j w ≠ 0}.Finite := by sorry
