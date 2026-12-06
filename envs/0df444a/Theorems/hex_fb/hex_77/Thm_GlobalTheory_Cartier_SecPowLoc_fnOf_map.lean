-- Prove2me | Theorems.hex_fb.hex_77.Thm_GlobalTheory_Cartier_SecPowLoc_fnOf_map
-- name    : GlobalTheory.Cartier.SecPowLoc.fnOf_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:43.884761+00:00
-- url     : https://prove2.me/theorems/fb77c0aa-e616-5b74-91f2-1d772d8cbf13
-- title:
--   Sec Pow Loc: fn Of map
-- statement:
--   The Sec Pow Loc construction uses the fn Of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsLocallyGeneratedAffine.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsLocallyGeneratedAffine.lean#L11-L14

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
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

theorem GlobalTheory.Cartier.SecPowLoc.fnOf_map {X : Scheme.{0}} [IsIntegral X] {U V : X.Opens} (i : V ⟶ U)
    (h : genericPoint X ∈ V) (a : Γ(X, U)) :
    fnOf V h (X.presheaf.map i.op a) = fnOf U (i.le h) a := by sorry
