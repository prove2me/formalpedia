-- Prove2me | Theorems.hex_fe.hex_2c.Thm_GlobalTheory_CompanionTheory_CTFin_CapRes_blockL_apply
-- name    : GlobalTheory.CompanionTheory.CTFin.CapRes.blockL_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:13.487912+00:00
-- url     : https://prove2.me/theorems/fe2c0dd2-268c-5425-8bda-e3bbee09c78c
-- title:
--   Cap Res: block L apply
-- statement:
--   The Cap Res construction uses the block L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CapelliAuxiliaryStatement.lean#L55-L57

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_db.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliAuxiliaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.CapRes
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a b n : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.CapRes.blockL_apply (e : Fin a ⊕ Fin b ≃ Fin n) (x : Lie E a) (p q : Fin a ⊕ Fin b) :
    blockL e x (e p) (e q) = fromBlocks (Matrix.of x) 0 0 0 p q := by sorry
