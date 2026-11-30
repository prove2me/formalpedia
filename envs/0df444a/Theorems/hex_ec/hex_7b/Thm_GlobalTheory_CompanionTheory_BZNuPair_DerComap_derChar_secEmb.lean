-- Prove2me | Theorems.hex_ec.hex_7b.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_derChar_secEmb
-- name    : GlobalTheory.CompanionTheory.BZNuPair.DerComap.derChar_secEmb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:31:33.804619+00:00
-- url     : https://prove2.me/theorems/ec7b46cf-f9f3-59cc-9b0a-6a66c6580f6b
-- title:
--   Der Comap: der Char sec Emb
-- statement:
--   The Der Comap construction uses the der Char sec Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L196-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerKernelPullbackJacquet.lean#L196-L231

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)

theorem GlobalTheory.CompanionTheory.BZNuPair.DerComap.derChar_secEmb (ψ : AddChar k Circle) (u : unipB k (Fin (d 1)))
    (hs : secEmb d h (u : GL (Fin (d 1)) k) ∈ derUnip k N (d 0)) :
    derChar k ψ N (d 0) ⟨_, hs⟩ = whitChar ψ (d 1) u := by sorry
