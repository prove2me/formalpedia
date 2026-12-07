-- Prove2me | Theorems.hex_f4.hex_0f.Thm_UpperTheory_KN_linearIndependent_Ql_productBasis_of_Zl_lattice
-- name    : UpperTheory.KN.linearIndependent_Ql_productBasis_of_Zl_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:46.648151+00:00
-- url     : https://prove2.me/theorems/f40f8998-be66-5cb5-8315-d1f3e5980d81
-- title:
--   KN: linear Independent Ql product Basis of Zl lattice
-- statement:
--   The KN construction uses the linear Independent Ql product Basis of Zl lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/LinearIndependentQlProductBasisOfZlLattice.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/LinearIndependentQlProductBasisOfZlLattice.lean#L35-L47

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_5f.hex_99.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_FilZeroEqRangeCDAndCDInjective
import Definitions.hex_25.hex_ca.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_CoeffEqZeroOfSumTmulLinearIndependentEqZero
import Definitions.hex_71.hex_37.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LinearIndependentQlIntegerBasisSmulLatticeBasis
import Definitions.hex_45.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSumTmul
import Definitions.hex_f9.hex_61.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LinearIndependentQlProductBasisOfZlLattice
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

theorem UpperTheory.KN.linearIndependent_Ql_productBasis_of_Zl_lattice :
    ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (T : QLat LL) (Pl : LocPrime l) (AI : LocAinf l Pl) (Td : LocTied l Pl AI) (act : OD l ↥(OL LL) →+ (T.V ⊗[ℚ_[l]] Pl.R.BdR →+ T.V ⊗[ℚ_[l]] Pl.R.BdR)), (∀ (o : ↥(OL LL)) (b : Per.BdRp l) (v : T.V) (c : Pl.R.BdR), act (o ⊗ₜ[ℤ_[l]] b) (v ⊗ₜ[ℚ_[l]] c) = ((o : ↥LL.1) • v) ⊗ₜ[ℚ_[l]] (GlobalTheory.BKGal.JumpDR.cD Td b * c)) → ∀ (κ : Type) [Fintype κ] (b : Module.Basis κ ↥(OL LL) ↥T.L.T), ∀ d : κ → OD l ↥(OL LL), ∑ k, act (d k) (((b k : ↥T.L.T) : T.V) ⊗ₜ[ℚ_[l]] (1 : Pl.R.BdR)) = 0 → ∀ k, d k = 0 := by sorry
