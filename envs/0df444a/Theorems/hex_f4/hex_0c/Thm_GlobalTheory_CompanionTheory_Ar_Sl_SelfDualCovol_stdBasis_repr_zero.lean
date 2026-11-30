-- Prove2me | Theorems.hex_f4.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_SelfDualCovol_stdBasis_repr_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.stdBasis_repr_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:16:55.74407+00:00
-- url     : https://prove2.me/theorems/f40cce28-c3c7-46db-a00f-24c44c7de84d
-- title:
--   Self Dual Covol: std Basis repr zero
-- statement:
--   The Self Dual Covol construction uses the std Basis repr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean#L10-L12

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol

theorem GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.stdBasis_repr_zero {g : ℕ} (z : Fin g → ℂ) (j : Fin g) :
    (stdBasis g).repr z ⟨j, 0⟩ = (z j).re := by sorry
