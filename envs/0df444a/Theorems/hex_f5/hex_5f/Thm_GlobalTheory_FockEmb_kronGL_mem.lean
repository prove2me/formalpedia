-- Prove2me | Theorems.hex_f5.hex_5f.Thm_GlobalTheory_FockEmb_kronGL_mem
-- name    : GlobalTheory.FockEmb.kronGL_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:25:35.71313+00:00
-- url     : https://prove2.me/theorems/f55f13c0-0a46-55d5-aa22-aee5fcbe1ff6
-- title:
--   Fock Emb: kron GL mem
-- statement:
--   The Fock Emb construction uses the kron GL mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCoverTensorHom.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCoverTensorHom.lean#L53-L60

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory
open scoped Matrix Kronecker
noncomputable section
open GlobalTheory
open GlobalTheory.FockEmb

theorem GlobalTheory.FockEmb.kronGL_mem {p q r s : ℕ} {g : GL (Ix p q) ℂ} {h : GL (Ix r s) ℂ}
    (hg : g ∈ Formalism.UG.Upq p q) (hh : h ∈ Formalism.UG.Upq r s) :
    kronGL p q r s (g, h) ∈ Formalism.UG.Upq (p * r + q * s) (p * s + q * r) := by sorry
