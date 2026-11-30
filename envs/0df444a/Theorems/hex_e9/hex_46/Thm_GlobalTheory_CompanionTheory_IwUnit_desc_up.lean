-- Prove2me | Theorems.hex_e9.hex_46.Thm_GlobalTheory_CompanionTheory_IwUnit_desc_up
-- name    : GlobalTheory.CompanionTheory.IwUnit.desc_up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:01:19.660286+00:00
-- url     : https://prove2.me/theorems/e9466b8e-c4be-5593-afcb-a70b25725640
-- title:
--   Iw Unit: desc up
-- statement:
--   The Iw Unit construction uses the desc up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L273-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriUnipotentDatum.lean#L273-L285

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L} {σ : L →+* L}

theorem GlobalTheory.CompanionTheory.IwUnit.desc_up
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {x : GU σ n} (hx : x ∈ IwU σ n) :
    ∃ c ∈ IwU σ n ⊓ upSub.subgroupOf (GU σ n), ∃ b ∈ IwU σ n ⊓ diagSub.subgroupOf (GU σ n),
      ∃ a ∈ IwU σ n ⊓ lowSub.subgroupOf (GU σ n), x = c * b * a := by sorry
