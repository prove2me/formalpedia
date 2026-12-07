-- Prove2me | Theorems.hex_de.hex_f0.Thm_GlobalTheory_CompanionTheory_GodementFE_key
-- name    : GlobalTheory.CompanionTheory.GodementFE.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:38.165756+00:00
-- url     : https://prove2.me/theorems/def04c40-f7ad-5773-8250-13c0d3d818c5
-- title:
--   Godement FE: key
-- statement:
--   The Godement FE construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L290-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L290-L318

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.key (hT : TateFunctionalEquationComplex) (k : ℕ) (f : SchwartzMap (Fin 2 → ℂ) ℂ) (n : ℤ) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ a : ℂˣ, W2 k f (d2 a) * chC n (s - 1 / 2) a ∂mulC =
      (1 / 2) * (-1) ^ (n - (2 * (k : ℤ) - 2)) * gC (-(n - (2 * (k : ℤ) - 2))) (1 - s) *
        ∫ x : ℂˣ, chC (n + (2 * (k : ℤ) - 2)) s x *
          ∫ u : ℂˣ, f ![(x : ℂ), (u : ℂ)] * chC (-(n - (2 * (k : ℤ) - 2))) (1 - s) u ∂mulC ∂mulC := by sorry
