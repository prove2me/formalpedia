-- Prove2me | Theorems.hex_e8.hex_17.Thm_GroundTheory_Global_Elliptic_baseChange_map_algEquiv
-- name    : GroundTheory.Global.Elliptic.baseChange_map_algEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:03.234556+00:00
-- url     : https://prove2.me/theorems/e817fd68-8095-5bd5-9ba3-cc78fcfbd389
-- title:
--   Elliptic: base Change map alg Equiv
-- statement:
--   The Elliptic construction uses the base Change map alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L18-L23

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
variable {F : Type*} [Field F] [Algebra F ℂ] (A : WeierstrassCurve F)

theorem GroundTheory.Global.Elliptic.baseChange_map_algEquiv (ρ : ℂ ≃ₐ[F] ℂ) :
    (A.baseChange ℂ).map (ρ : ℂ →+* ℂ) = A.baseChange ℂ := by sorry
