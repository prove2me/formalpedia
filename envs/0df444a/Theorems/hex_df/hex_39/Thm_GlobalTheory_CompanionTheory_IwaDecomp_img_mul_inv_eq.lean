-- Prove2me | Theorems.hex_df.hex_39.Thm_GlobalTheory_CompanionTheory_IwaDecomp_img_mul_inv_eq
-- name    : GlobalTheory.CompanionTheory.IwaDecomp.img_mul_inv_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:45.086607+00:00
-- url     : https://prove2.me/theorems/df39b2ac-697f-5786-8461-7fc48349bfbb
-- title:
--   Iwa Decomp: img mul inv eq
-- statement:
--   The Iwa Decomp construction uses the img mul inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L137-L140

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module PositivityTheory.Rg.BcB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDecomp
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwaDecomp.img_mul_inv_eq {g k : GL (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)} (h : img k (img g⁻¹ W) = W) :
    img (g * k⁻¹) W = W := by sorry
