-- Prove2me | Theorems.hex_f8.hex_34.Thm_GlobalTheory_HeightCounting_BlocksUnique_not_cusp
-- name    : GlobalTheory.HeightCounting.BlocksUnique.not_cusp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:19:10.861501+00:00
-- url     : https://prove2.me/theorems/f834eedf-f5a1-59cc-a7d5-df537aea5858
-- title:
--   Blocks Unique: not cusp
-- statement:
--   The Blocks Unique construction uses the not cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SpecialNotMono0.lean#L65-L79

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_b2.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpecialNotMono0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.L2.Host GlobalTheory.WeilDeligne

theorem GlobalTheory.HeightCounting.BlocksUnique.not_cusp {D : D7} (h : BlocksUnique D) (χ : D.naut.CG 1) (hχ : D.naut.csd χ) (hχ' : D.naut.ralg χ)
    (π : D.naut.CG D.R.r) (hπ : D.naut.csd π) (hπ' : D.naut.ralg π) :
    ¬ ∀ w, IsSplitPl D.host w →
      isoLoc D.nd D.naut [⟨1, χ, D.R.r⟩] w = isoLoc D.nd D.naut [⟨D.R.r, π, 1⟩] w := by sorry
