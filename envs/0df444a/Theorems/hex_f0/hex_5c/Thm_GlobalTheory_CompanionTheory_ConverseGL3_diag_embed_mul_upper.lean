-- Prove2me | Theorems.hex_f0.hex_5c.Thm_GlobalTheory_CompanionTheory_ConverseGL3_diag_embed_mul_upper
-- name    : GlobalTheory.CompanionTheory.ConverseGL3.diag_embed_mul_upper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:00.225617+00:00
-- url     : https://prove2.me/theorems/f05cbbf7-ab2c-51f3-bc2d-a3aad7a35961
-- title:
--   Converse GL3: diag embed mul upper
-- statement:
--   The Converse GL3 construction uses the diag embed mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremConstantTerm.lean#L69-L76

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_bc.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3
local notation "A" => algebraMap ℚ 𝔸[ℚ]
attribute [local instance] GlobalTheory.CompanionTheory.ConverseGL3.countable_GL2

theorem GlobalTheory.CompanionTheory.ConverseGL3.diag_embed_mul_upper (γ : GL (Fin 2) ℚ) (u v : 𝔸[ℚ]) :
    dia (e1 γ) * uni 0 u v =
      uni 0 (A (γ.val 0 0) * u + A (γ.val 0 1) * v) (A (γ.val 1 0) * u + A (γ.val 1 1) * v) * dia (e1 γ) := by sorry
