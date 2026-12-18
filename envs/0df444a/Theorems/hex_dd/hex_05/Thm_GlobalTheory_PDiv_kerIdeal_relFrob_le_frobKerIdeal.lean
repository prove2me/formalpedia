-- Prove2me | Theorems.hex_dd.hex_05.Thm_GlobalTheory_PDiv_kerIdeal_relFrob_le_frobKerIdeal
-- name    : GlobalTheory.PDiv.kerIdeal_relFrob_le_frobKerIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:54:39.613381+00:00
-- url     : https://prove2.me/theorems/dd059b84-eea7-5208-b09c-b56fb6f740dd
-- title:
--   PDiv: ker Ideal rel Frob le frob Ker Ideal
-- statement:
--   The PDiv construction uses the ker Ideal rel Frob le frob Ker Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeFrobeniusKernelIdealLeFrobeniusKernelIde.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeFrobeniusKernelIdealLeFrobeniusKernelIde.lean#L24-L44

import Mathlib
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra Bialgebra
open GlobalTheory GlobalTheory.PDiv
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDiv.kerIdeal_relFrob_le_frobKerIdeal (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (h : (p : R) = 0) (G : PDivGroup p R) (n : ℕ) :
    kerIdeal ((relFrob h G).app n) ≤ frobKerIdeal p R (G.A n) := by sorry
