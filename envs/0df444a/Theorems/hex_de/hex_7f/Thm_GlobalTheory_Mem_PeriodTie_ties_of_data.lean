-- Prove2me | Theorems.hex_de.hex_7f.Thm_GlobalTheory_Mem_PeriodTie_ties_of_data
-- name    : GlobalTheory.Mem.PeriodTie.ties_of_data
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:37:45.118066+00:00
-- url     : https://prove2.me/theorems/de7f9cff-86d5-552e-a365-443e4bec925f
-- title:
--   Period Tie: ties of data
-- statement:
--   The Period Tie construction uses the ties of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L353-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L353-L373

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob GlobalTheory.Mem.TruePeriods
open Formalism.L2.GlobalTheoryTheory

theorem GlobalTheory.Mem.PeriodTie.ties_of_data {D : D7} {δ : ℂ} (hF : FieldOK D.host D.what₂.embLL D.embE) (h : IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ)
    (h2 : g2 (lamOf D D.host.ccK δ) ∈ coefM D) (h3 : g3 (lamOf D D.host.ccK δ) ∈ coefM D) :
    OmegaCompatible (retie D) δ ∧ DataIn D (tor0 D D.host.ccK δ) (coefM D) ∧ ∀ s : D.what₂.LL →+* ℂ,
      ∃ G, IsTheta0 D.host.d (lamConj (coefM D) (conjOf (imEquiv D.what₂.embLL).toRingEquiv s)
          (lamOf D D.host.ccK δ)) G ∧
        (retie D).gx.thOne s ^ 2 = normSq1 (lamConj (coefM D) (conjOf (imEquiv D.what₂.embLL).toRingEquiv s)
          (lamOf D D.host.ccK δ)) G := by sorry
