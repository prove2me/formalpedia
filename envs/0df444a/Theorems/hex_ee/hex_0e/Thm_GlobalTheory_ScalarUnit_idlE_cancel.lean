-- Prove2me | Theorems.hex_ee.hex_0e.Thm_GlobalTheory_ScalarUnit_idlE_cancel
-- name    : GlobalTheory.ScalarUnit.idlE_cancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:47:26.538295+00:00
-- url     : https://prove2.me/theorems/ee0e8b0b-41a2-5728-ac35-c25b3234466c
-- title:
--   Scalar Unit: idl E cancel
-- statement:
--   The Scalar Unit construction uses the idl E cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNumerator.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNumerator.lean#L34-L43

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Definitions.hex_0e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNumerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ScalarUnit
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ScalarUnit.idlE_cancel {G : Ideal (𝓞 E)} (hG : G ≠ ⊥) {X Y : Submodule (𝓞 E) E} (h : idlE G * X = idlE G * Y) :
    X = Y := by sorry
