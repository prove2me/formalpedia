-- Prove2me | Theorems.hex_fb.hex_c4.Thm_UpperTheory_KN_exists_BdRPlus_coeffs_of_mem_filZero_deRham
-- name    : UpperTheory.KN.exists_BdRPlus_coeffs_of_mem_filZero_deRham
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:40.078328+00:00
-- url     : https://prove2.me/theorems/fbc4ef18-ac04-567b-9ad5-ea9351f6fad5
-- title:
--   KN: exists Bd RPlus coeffs of mem fil Zero de Rham
-- statement:
--   The KN construction uses the exists Bd RPlus coeffs of mem fil Zero de Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsBdRPlusCoeffsOfMemFilZeroDeRham.lean#L42-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsBdRPlusCoeffsOfMemFilZeroDeRham.lean#L42-L64

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_5f.hex_99.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_FilZeroEqRangeCDAndCDInjective
import Definitions.hex_65.hex_a8.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsPrimePowSmulMemLattice
import Definitions.hex_c0.hex_fa.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsBdRPlusCoeffsOfMemFilZeroDeRham
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act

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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem UpperTheory.KN.exists_BdRPlus_coeffs_of_mem_filZero_deRham :
    ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (T : QLat LL) (Pl : LocPrime l) (AI : LocAinf l Pl) (Td : LocTied l Pl AI) (act : OD l ↥(OL LL) →+ (T.V ⊗[ℚ_[l]] Pl.R.BdR →+ T.V ⊗[ℚ_[l]] Pl.R.BdR)), (∀ (o : ↥(OL LL)) (b : Per.BdRp l) (v : T.V) (c : Pl.R.BdR), act (o ⊗ₜ[ℤ_[l]] b) (v ⊗ₜ[ℚ_[l]] c) = ((o : ↥LL.1) • v) ⊗ₜ[ℚ_[l]] (GlobalTheory.BKGal.JumpDR.cD Td b * c)) → ∀ (κ : Type) [Fintype κ] (b : Module.Basis κ ↥(OL LL) ↥T.L.T), ∀ v : T.V ⊗[ℚ_[l]] Pl.R.BdR, v ∈ FilV (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) (LL := ↥LL.1) (V := T.V) (0) → ∃ d : κ → OD l ↥(OL LL), v = ∑ k, act (d k) (((b k : ↥T.L.T) : T.V) ⊗ₜ[ℚ_[l]] (1 : Pl.R.BdR)) := by sorry
