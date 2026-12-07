-- Prove2me | Theorems.hex_f7.hex_8b.Thm_GlobalTheory_BaseCoef_thmT_descend
-- name    : GlobalTheory.BaseCoef.thmT_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:21.007258+00:00
-- url     : https://prove2.me/theorems/f78bf3ca-2801-59f5-964e-0c2741d48362
-- title:
--   Base Coef: thm T descend
-- statement:
--   The Base Coef construction uses the thm T descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TheoremTDescendSmallerCoefficients.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TheoremTDescendSmallerCoefficients.lean#L21-L36

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_49.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclIntegral
import Definitions.hex_cf.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralLatticeBasisLocalStatement
import Definitions.hex_31.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeHomBaseChangeOntoStatement
import Definitions.hex_45.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotentiallyCrystallineLatticeCoefficientExtensStatement
import Definitions.hex_17.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeJumpsMemLatticeCoefficientExtensionStatement
import Definitions.hex_af.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaThroughCharactersLatticeCoefficientExtensStatement
import Definitions.hex_00.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterSetMapCoefficientFieldPropertiesStatement
import Definitions.hex_45.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftableDescendsFromLargerCoefficientFieldStatement
import Definitions.hex_65.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralRetractionFiniteExtensionQlStatement
import Definitions.hex_e9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTDescendSmallerCoefficients
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory.BaseCoef
open GlobalTheory GlobalTheory.BaseCoef

theorem GlobalTheory.BaseCoef.thmT_descend : ∀ (l : ℕ) [Fact l.Prime] (Pl : LocPrime l) (K' : FinExt l) (h : (Formalism.MainNotions.ElementDenominator.qlExt l).1 ≤ K'.1) (hN : (GKin h).Normal) (hF : (GKin h).FiniteIndex) (hS : ∀ (g : Gl l) (c : ↥(K0 K')), ∃ c' : ↥(K0 K'), (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)).actB g (algebraMap ↥(K0 K') Pl.R.B c) = algebraMap ↥(K0 K') Pl.R.B c') (LL LL' : FinExt l), LL.1 ≤ LL'.1 → ∀ C : ℕ, Formalism.MainNotions.ElementDenominator.thmT (pc Pl h hN hF hS) LL' C → Formalism.MainNotions.ElementDenominator.thmT (pc Pl h hN hF hS) LL C := by sorry
