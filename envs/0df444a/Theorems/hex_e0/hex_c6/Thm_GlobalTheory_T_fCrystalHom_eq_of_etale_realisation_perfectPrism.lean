-- Prove2me | Theorems.hex_e0.hex_c6.Thm_GlobalTheory_T_fCrystalHom_eq_of_etale_realisation_perfectPrism
-- name    : GlobalTheory.T.fCrystalHom_eq_of_etale_realisation_perfectPrism
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:12.175533+00:00
-- url     : https://prove2.me/theorems/e0c614a3-f93d-5ef9-8e00-aac8f99baaa8
-- title:
--   T: f Crystal Hom eq of etale realisation perfect Prism
-- statement:
--   The T construction uses the f Crystal Hom eq of etale realisation perfect Prism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FCrystalHomEqOfEtaleRealisationPerfectPrismStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FCrystalHomEqOfEtaleRealisationPerfectPrismStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FCrystalHomEqOfEtaleRealisationPerfectPrism
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fa.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FCrystalHomEqOfEtaleRealisationPerfectPrismStatement
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fCrystalHom_eq_of_etale_realisation_perfectPrism : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (T' : Type) [AddCommGroup T'] [Module ℤ_[l] T'] (ρ' : ↥(GK K) → (T' →ₗ[ℤ_[l]] T')) (M M' : FCrys l ↥(OL K)) (j' : M'.M (ainfObj K) →ₛₗ[(inclW l).comp (ainfId K).toRingHom] (WCb l ⊗[ℤ_[l]] T')), Realises K M' (ainfObj K) (ainfId K) T' ρ' j' → ∀ u u' : FHom M M', (∀ x, j' (u.u (ainfObj K) x) = j' (u'.u (ainfObj K) x)) → u = u' := by sorry
