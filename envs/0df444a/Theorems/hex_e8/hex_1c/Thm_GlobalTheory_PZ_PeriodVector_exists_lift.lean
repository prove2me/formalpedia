-- Prove2me | Theorems.hex_e8.hex_1c.Thm_GlobalTheory_PZ_PeriodVector_exists_lift
-- name    : GlobalTheory.PZ.PeriodVector.exists_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:42.88248+00:00
-- url     : https://prove2.me/theorems/e81c38cf-3bab-5d46-8b11-ad4d1576a978
-- title:
--   Period Vector: exists lift
-- statement:
--   The Period Vector construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L222-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IterateFinrank.lean#L222-L261

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_00.hex_47.Thm_GlobalTheory_MemLoc_CrisMap_exists_lift
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Algebra ↥(K0 K) B] [IsScalarTower ℚ_[l] ↥(K0 K) B]

theorem GlobalTheory.PZ.PeriodVector.exists_lift (u : Per.Acris l →+* B) (hu : Function.Injective u) (κ : W0 K → ↥(K0 K))
    (hκ : ∀ w, algebraMap ↥(K0 K) ↥K.1 (κ w) = oK K (thetaW (fK K) K w))
    (hκ' : ∀ w, algebraMap ↥(K0 K) B (κ w) = u (aC l (wA l (fK K) w))) (t : BK K) (ht : t ≠ 0) :
    ∃ v : ↥K.1 ⊗[ℚ_[l]] B, v ≠ 0 ∧
      (∀ c : ↥(K0 K), ((1 : ↥K.1) ⊗ₜ[ℚ_[l]] algebraMap ↥(K0 K) B c) * v = algebraMap ↥(K0 K) ↥K.1 c • v) ∧
      ∀ (s : B →ₐ[ℚ_[l]] B) (s₀ : Per.Acris l → Per.Acris l) (S : BK K →+* BK K) (x : ↥K.1),
        (∀ c, s (algebraMap ↥(K0 K) B c) = algebraMap ↥(K0 K) B c) → (∀ a, s (u a) = u (s₀ a)) →
        (∀ a, S (toB K (inC K a)) = toB K (inC K (s₀ a))) → (∀ c, S (inK K c) = inK K c) →
        S t = inK K x * t → Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥K.1) s v = x • v := by sorry
