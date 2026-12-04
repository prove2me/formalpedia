-- Prove2me | Theorems.hex_e9.hex_6f.Thm_P2M_GlobalTheory_PrismS_Poly_coe_eval__cc8c820bc334
-- name    : P2M_GlobalTheory_PrismS_Poly_coe_eval__cc8c820bc334
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:20.013723+00:00
-- url     : https://prove2.me/theorems/e96fb621-b4f7-5f9c-b036-12d07055c892
-- title:
--   P2 M Global Theory Prism S Poly coe eval  cc8c820bc334: P2 M Global Theory Prism S Poly coe eval  cc8c820bc334
-- statement:
--   The P2 M Global Theory Prism S Poly coe eval  cc8c820bc334 construction uses the P2 M Global Theory Prism S Poly coe eval  cc8c820bc334 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicIntegersEqWittZetaSubOne.lean#L86-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicIntegersEqWittZetaSubOne.lean#L86-L96

import Mathlib
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicIntegersEqWittZetaSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.PrismS Polynomial
open scoped IntermediateField
open GlobalTheory GlobalTheory.PrismS GlobalTheory.PrismS.Poly
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_PrismS_Poly_coe_eval__cc8c820bc334 (K : FinExt l) (π : Om l) (t : OC l) (ht : (t : ℂ_[l]) = (π : ℂ_[l]))
    (r : (WK K)[X]) : ((r.eval₂ (intToOC (unr K)) t : OC l) : ℂ_[l]) =
      algebraMap (Om l) ℂ_[l] (aeval π (r.map ((OL (unr K)).val.toRingHom : WK K →+* ↥(K0 K)))) := by sorry

alias «GlobalTheory».«PrismS».«Poly».«coe_eval₂» := P2M_GlobalTheory_PrismS_Poly_coe_eval__cc8c820bc334
