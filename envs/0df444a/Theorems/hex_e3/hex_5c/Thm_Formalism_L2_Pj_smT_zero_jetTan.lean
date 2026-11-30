-- Prove2me | Theorems.hex_e3.hex_5c.Thm_Formalism_L2_Pj_smT_zero_jetTan
-- name    : Formalism.L2.Pj.smT_zero_jetTan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:50:14.003089+00:00
-- url     : https://prove2.me/theorems/e35cb1fe-1b74-57fa-a4d5-db95d395cbc4
-- title:
--   Pj: sm T zero jet Tan
-- statement:
--   The Pj construction uses the sm T zero jet Tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L463-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L463-L489

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {G : Over X0} [GrpObj G]

theorem Formalism.L2.Pj.smT_zero_jetTan {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {κ : Type} [DecidableEq κ] (ℓ : κ) (m : ℕ)
    (x : overAt x0 (Jet S κ (m + 1)) ⟶ G) (hx : homAt x0 (jetAug : Jet S κ (m + 1) →ₐ[S] S) ≫ x = 1) :
    smT x0 0 (homAt x0 (jetTan ℓ : Jet S κ (m + 1) →ₐ[S] DualNumber S) ≫ x) = 1 := by sorry
