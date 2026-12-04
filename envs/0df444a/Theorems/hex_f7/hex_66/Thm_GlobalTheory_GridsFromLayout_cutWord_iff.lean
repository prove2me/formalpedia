-- Prove2me | Theorems.hex_f7.hex_66.Thm_GlobalTheory_GridsFromLayout_cutWord_iff
-- name    : GlobalTheory.GridsFromLayout.cutWord_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:04:38.653232+00:00
-- url     : https://prove2.me/theorems/f7660631-332b-51b6-9d85-de8dc65a736b
-- title:
--   Grids From Layout: cut Word iff
-- statement:
--   The Grids From Layout construction uses the cut Word iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveGridLiftGridOfLayoutNormaliserBound.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveGridLiftGridOfLayoutNormaliserBound.lean#L10-L23

import Mathlib
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveGridLiftGridOfLayoutNormaliserBound
import Theorems.hex_49.hex_94.Thm_Formalism_FourierDecayAlt_P_PBD_cutWord_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GridsFromLayout
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
noncomputable section

theorem GlobalTheory.GridsFromLayout.cutWord_iff (P : M.Par) (l0 : ℕ) (w : List C.Letter) :
    KB.CutWord P l0 w ↔ (∀ l ∈ w, I.OnCut P.u P.u' l0 l.2) ∧ w.Pairwise (fun l l' => 2 < |l.2 - l'.2|) := by sorry
