-- Prove2me | Theorems.hex_ea.hex_f7.Thm_GlobalTheory_ScalarFrob_finite_case
-- name    : GlobalTheory.ScalarFrob.finite_case
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:12.621466+00:00
-- url     : https://prove2.me/theorems/eaf72183-5f0a-5b3d-a2f2-d25a6d4d06a4
-- title:
--   Scalar Frob: finite case
-- statement:
--   The Scalar Frob construction uses the finite case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstHalfLocalCohomologyVanishingOfLocalDualityT.lean#L102-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FirstHalfLocalCohomologyVanishingOfLocalDualityT.lean#L102-L133

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalarStatement
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ScalarFrob
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.ScalarFrob.finite_case (h1 : LocalFiniteness) (h2 : LocalTateDuality) (h3 : LocalEulerChar) (hA : IsPlaceOver A v)
    (hv : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) {r : ℕ} (hr : 0 < r) {M : Type} [AddCommGroup M] [Module (ZMod (l ^ r)) M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] (rho : Representation (ZMod (l ^ r)) (Dec (F := F) A) M)
    (hc : ContAction rho) (φ : Dec (F := F) A) (hφ : IsFrob A (normV v) (φ : G F Ω))
    (ha : ∀ m, rho φ m = m → m = 0) (hb : ∀ m, rho φ m = normV v • m → m = 0) :
    Subsingleton (H1 rho) ∧ Subsingleton (H2 rho) := by sorry
