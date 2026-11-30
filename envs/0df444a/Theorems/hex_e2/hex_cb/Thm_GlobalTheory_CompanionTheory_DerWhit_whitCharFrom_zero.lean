-- Prove2me | Theorems.hex_e2.hex_cb.Thm_GlobalTheory_CompanionTheory_DerWhit_whitCharFrom_zero
-- name    : GlobalTheory.CompanionTheory.DerWhit.whitCharFrom_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:38:03.245125+00:00
-- url     : https://prove2.me/theorems/e2cbe88e-830c-5a6e-9968-8907d3e149f8
-- title:
--   Der Whit: whit Char From zero
-- statement:
--   The Der Whit construction uses the whit Char From zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeZeroWhittakerKernel.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeZeroWhittakerKernel.lean#L27-L36

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DerWhit

theorem GlobalTheory.CompanionTheory.DerWhit.whitCharFrom_zero {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (N : ℕ) (u : unipB k (Fin N)) :
    whitCharFrom k ψ N 0 u = whitChar ψ N u := by sorry
