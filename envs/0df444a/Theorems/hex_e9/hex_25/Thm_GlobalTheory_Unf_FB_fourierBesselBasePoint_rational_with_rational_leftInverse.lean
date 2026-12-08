-- Prove2me | Theorems.hex_e9.hex_25.Thm_GlobalTheory_Unf_FB_fourierBesselBasePoint_rational_with_rational_leftInverse
-- name    : GlobalTheory.Unf.FB.fourierBesselBasePoint_rational_with_rational_leftInverse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:17:58.175612+00:00
-- url     : https://prove2.me/theorems/e925c3bf-6a38-583a-b6c1-720d7157298a
-- title:
--   FB: fourier Bessel Base Point rational with rational left Inverse
-- statement:
--   The FB construction uses the fourier Bessel Base Point rational with rational left Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierBesselBasePointRationalWithRationalLeftIn.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierBesselBasePointRationalWithRationalLeftIn.lean#L78-L80

import Mathlib
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_9c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselBasePointRationalWithRationalLeftIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB
variable {D : D7} {σ : ℕ}

theorem GlobalTheory.Unf.FB.fourierBesselBasePoint_rational_with_rational_leftInverse : ∀ (D : D7) (σ : ℕ) (B : BesLev D σ),
    (∃ P ∈ ratMx D (σ + 1) B.V.rank, P ⬝ x0 B = 1) ∧ x0 B ∈ ratMx D B.V.rank (σ + 1) := by sorry
