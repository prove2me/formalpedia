-- Prove2me | Theorems.hex_fc.hex_5d.Thm_GlobalTheory_Cartier_SecPowLoc_exists_pow_regularAt_on
-- name    : GlobalTheory.Cartier.SecPowLoc.exists_pow_regularAt_on
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:52:42.405889+00:00
-- url     : https://prove2.me/theorems/fc5da25c-405a-52e5-a467-3b97a96a0eb1
-- title:
--   Sec Pow Loc: exists pow regular At on
-- statement:
--   The Sec Pow Loc construction uses the exists pow regular At on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsLocallyGeneratedAffine.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsLocallyGeneratedAffine.lean#L16-L35

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffine
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.SecPowLoc

theorem GlobalTheory.Cartier.SecPowLoc.exists_pow_regularAt_on {X : Scheme.{0}} [IsIntegral X] (D : CartierDiv X)
    (f : X.functionField) (t : Γ(X, ⊤)) (hf : ∀ z ∈ X.basicOpen t, D.RegularAt z f)
    (W : X.Opens) (hW : IsAffineOpen W) (g : X.functionFieldˣ) (hg : ∀ z ∈ W, D.IsEqn z g)
    {y : X} (hy : y ∈ W) (ht : genericPoint X ∈ X.basicOpen t) :
    ∃ n : ℕ, ∀ z ∈ W, D.RegularAt z (t ^ n • f) := by sorry
