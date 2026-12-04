-- Prove2me | Theorems.hex_e4.hex_89.Thm_GlobalTheory_CompanionTheory_TorusCh_exists_isCompact_ratCent_mul
-- name    : GlobalTheory.CompanionTheory.TorusCh.exists_isCompact_ratCent_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:13:19.495132+00:00
-- url     : https://prove2.me/theorems/e4898b0c-53ef-5460-9dcc-538ecd0297f8
-- title:
--   Torus Ch: exists is Compact rat Cent mul
-- statement:
--   The Torus Ch construction uses the exists is Compact rat Cent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralizerCompactReduction.lean#L60-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralizerCompactReduction.lean#L60-L76

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_b5.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSdot
import Definitions.hex_ad.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralizerCompactReduction
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.TorusCh.exists_isCompact_ratCent_mul :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : GL (Fin n) E) (C : Set (GA E n)), IsCompact C →
      ∃ C' : Set (GA E n), IsCompact C' ∧ ∀ t ∈ adCent d, t ∈ ((ratGL E n).range : Set (GA E n)) * C →
        t ∈ (ratCent d : Set (GA E n)) * C' := by sorry
