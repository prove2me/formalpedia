-- Prove2me | Theorems.hex_e2.hex_8b.Thm_GlobalTheory_CompanionTheory_CentralDom_val_conj_eq
-- name    : GlobalTheory.CompanionTheory.CentralDom.val_conj_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:15:27.312073+00:00
-- url     : https://prove2.me/theorems/e28b36d6-4865-5aab-b35f-67fff64b9e43
-- title:
--   Central Dom: val conj eq
-- statement:
--   The Central Dom construction uses the val conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralStrictlyDominantExists.lean#L75-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralStrictlyDominantExists.lean#L75-L98

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_53.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZero
import Definitions.hex_7d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.CentralDom.val_conj_eq (l : Fin N → ℤ) (c : ℕ) (y : GL (Fin N) k)
    (hy : ∀ i j, l i ≤ l j → (y : Matrix (Fin N) (Fin N) k) i j = (1 : Matrix (Fin N) (Fin N) k) i j) :
    ((Zls.diagPow k N ((c : ℤ) • l) * y * (Zls.diagPow k N ((c : ℤ) • l))⁻¹ : GL (Fin N) k) :
        Matrix (Fin N) (Fin N) k) =
      contractMat l (((Zls.unifU k : kˣ) : k) ^ c) (y : Matrix (Fin N) (Fin N) k) := by sorry
