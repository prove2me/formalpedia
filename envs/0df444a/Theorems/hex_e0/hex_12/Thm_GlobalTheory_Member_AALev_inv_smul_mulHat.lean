-- Prove2me | Theorems.hex_e0.hex_12.Thm_GlobalTheory_Member_AALev_inv_smul_mulHat
-- name    : GlobalTheory.Member.AALev.inv_smul_mulHat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:59:53.994127+00:00
-- url     : https://prove2.me/theorems/e0124705-e95e-5149-994e-6a9b29667c6f
-- title:
--   AALev: inv smul mul Hat
-- statement:
--   The AALev construction uses the inv smul mul Hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CongruenceLatticeFractionalMultipleAgree.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/CongruenceLatticeFractionalMultipleAgree.lean#L81-L94

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member GlobalTheory.Member.AALev
open GlobalTheory.AdLat
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.Member.AALev.inv_smul_mulHat (L : Submodule (𝓞 E) (Fin n → E)) {A : FractionalIdeal (𝓞 E)⁰ E} (hA : A ≠ 0)
    {a' : E} (ha' : a' ∈ A⁻¹) {w : Fin n → RA F E} (hw : w ∈ mulHat A (hat F (L : Set (Fin n → E)))) :
    ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] a' : RA F E) • w ∈ hat F (L : Set (Fin n → E)) := by sorry
