-- Prove2me | Theorems.hex_e9.hex_10.Thm_CompanionTheory_D_gk_RF_expand
-- name    : CompanionTheory.D.gk.RF.expand
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:31:57.264732+00:00
-- url     : https://prove2.me/theorems/e9102410-be9d-5fbd-8693-01cabec1394f
-- title:
--   RF: expand
-- statement:
--   The RF construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RealParabolicDecomposition.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/RealParabolicDecomposition.lean#L131-L136

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.REAL
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)}

theorem CompanionTheory.D.gk.RF.expand {p q : Matrix (Fin n) (Fin n) ℂ} (hp : p * p = p) (hq : q * q = q) (hpq : p * q = 0) (hqp : q * p = 0)
    (a b c d : ℂ) : (1 + a • p + b • q) * (1 + c • p + d • q) =
      1 + (a + c + a * c) • p + (b + d + b * d) • q := by sorry
