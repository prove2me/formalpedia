-- Prove2me | Theorems.hex_e6.hex_c7.Thm_GlobalTheory_CompanionTheory_BZCore_exists_gl_mulVec_eq
-- name    : GlobalTheory.CompanionTheory.BZCore.exists_gl_mulVec_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:50.056858+00:00
-- url     : https://prove2.me/theorems/e6c70335-f908-5b1a-a0f5-0ce8669e5ff0
-- title:
--   BZCore: exists gl mul Vec eq
-- statement:
--   The BZCore construction uses the exists gl mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingTwistedModulus.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvariantPairingTwistedModulus.lean#L18-L36

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Definitions.hex_3a.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZpowMulVec
import Definitions.hex_00.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeScalingLawsStatement
import Definitions.hex_df.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingLatticeRefinementCardStatement
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenStandardLatticeStabilizerStatement
import Definitions.hex_4c.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrbitGLNearOneStatement
import Definitions.hex_48.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaximumPrincipleLatticeFunctionsStatement
import Definitions.hex_cc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionLatticeIndicatorSumStatement
import Definitions.hex_43.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingTwistedModulus
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_6a.hex_48.Thm_GlobalTheory_HermWitt_exists_gl_mulVec_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair GlobalTheory.CompanionTheory.BZCore
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore

theorem GlobalTheory.CompanionTheory.BZCore.exists_gl_mulVec_eq {k : Type} [Field k] {d : ℕ} (e x : Fin d → k) (he : e ≠ 0) (hx : x ≠ 0) :
    ∃ g : GL (Fin d) k, (g : Matrix (Fin d) (Fin d) k).mulVec e = x := by sorry
