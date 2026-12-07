-- Prove2me | Theorems.hex_ef.hex_b5.Thm_GlobalTheory_CompanionTheory_TorusAdj_conj_one_add
-- name    : GlobalTheory.CompanionTheory.TorusAdj.conj_one_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:29.135965+00:00
-- url     : https://prove2.me/theorems/efb5240c-7e6a-5c68-b618-652913a4ea84
-- title:
--   Torus Adj: conj one add
-- statement:
--   The Torus Adj construction uses the conj one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LambdaInvolutionNeg.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LambdaInvolutionNeg.lean#L15-L22

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Definitions.hex_6c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugatePlacesFacts
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LambdaInvolutionNeg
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAdj

theorem GlobalTheory.CompanionTheory.TorusAdj.conj_one_add {R : Type} [Ring R] (U A D Di : R) (h1 : D * Di = 1) (h2 : Di * D = 1) :
    D * (1 + (U - 1) * A) * Di = 1 + (D * U * Di - 1) * (D * A * Di) := by sorry
