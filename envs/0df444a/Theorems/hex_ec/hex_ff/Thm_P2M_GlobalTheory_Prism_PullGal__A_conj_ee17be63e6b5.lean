-- Prove2me | Theorems.hex_ec.hex_ff.Thm_P2M_GlobalTheory_Prism_PullGal__A_conj_ee17be63e6b5
-- name    : P2M_GlobalTheory_Prism_PullGal__A_conj_ee17be63e6b5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:02.786437+00:00
-- url     : https://prove2.me/theorems/ecffa0b7-ce06-5282-903b-60f77ad1045d
-- title:
--   P2 M Global Theory Prism Pull Gal  A conj ee17be63e6b5: P2 M Global Theory Prism Pull Gal  A conj ee17be63e6b5
-- statement:
--   The P2 M Global Theory Prism Pull Gal  A conj ee17be63e6b5 construction uses the P2 M Global Theory Prism Pull Gal  A conj ee17be63e6b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisesEtaleFCrystalPullbackGalois.lean#L307-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealisesEtaleFCrystalPullbackGalois.lean#L307-L310

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealisesEtaleFCrystalPullbackGalois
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
noncomputable section
open GlobalTheory GlobalTheory.Prism GlobalTheory.Prism.PullGal
variable {l : ℕ} [hl : Fact l.Prime]
variable {K : FinExt l} {E : FCrys l ↥(OL K)} {T : Type} [AddCommGroup T] [Module ℤ_[l] T]
  {ρ : ↥(GK K) → (T →ₗ[ℤ_[l]] T)}

theorem P2M_GlobalTheory_Prism_PullGal__A_conj_ee17be63e6b5 (g h : GQ l) (a : Ainf l) : Per.σA g⁻¹ (Per.σA h a) = Per.σA (g⁻¹ * h * g) (Per.σA g⁻¹ a) := by sorry

alias «GlobalTheory».«Prism».«PullGal».«σA_conj» := P2M_GlobalTheory_Prism_PullGal__A_conj_ee17be63e6b5
