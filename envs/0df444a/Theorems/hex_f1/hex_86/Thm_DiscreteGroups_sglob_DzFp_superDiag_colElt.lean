-- Prove2me | Theorems.hex_f1.hex_86.Thm_DiscreteGroups_sglob_DzFp_superDiag_colElt
-- name    : DiscreteGroups.sglob.DzFp.superDiag_colElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:07.585447+00:00
-- url     : https://prove2.me/theorems/f186fc67-1891-5f07-8a3b-44a297b98051
-- title:
--   Dz Fp: super Diag col Elt
-- statement:
--   The Dz Fp construction uses the super Diag col Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L92-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L92-L112

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzFp.superDiag_colElt {m : ℕ} (a : Fin (m + 1) → R) (i : Fin m) (ha : a i.succ = 0) :
    superDiag (colElt a i.succ ha) = a i.castSucc := by sorry
