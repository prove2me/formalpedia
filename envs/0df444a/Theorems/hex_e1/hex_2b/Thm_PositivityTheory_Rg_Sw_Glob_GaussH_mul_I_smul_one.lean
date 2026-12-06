-- Prove2me | Theorems.hex_e1.hex_2b.Thm_PositivityTheory_Rg_Sw_Glob_GaussH_mul_I_smul_one
-- name    : PositivityTheory.Rg.Sw.Glob.GaussH.mul_I_smul_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:33.175854+00:00
-- url     : https://prove2.me/theorems/e12b55d1-a74e-5cea-8fd5-157160f5b755
-- title:
--   Gauss H: mul I smul one
-- statement:
--   The Gauss H construction uses the mul I smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussJ.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GaussJ.lean#L12-L13

import Definitions.hex_a0.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussI
import Definitions.hex_d0.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.GaussH.mul_I_smul_one (X : Matrix (Fin n) (Fin n) ℂ) : X * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.I • X := by sorry
