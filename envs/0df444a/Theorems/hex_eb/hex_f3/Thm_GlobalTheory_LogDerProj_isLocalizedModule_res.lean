-- Prove2me | Theorems.hex_eb.hex_f3.Thm_GlobalTheory_LogDerProj_isLocalizedModule_res
-- name    : GlobalTheory.LogDerProj.isLocalizedModule_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:30:27.240014+00:00
-- url     : https://prove2.me/theorems/ebf34ab8-7c63-503f-a084-ca0104b7cd69
-- title:
--   Log Der Proj: is Localized Module res
-- statement:
--   The Log Der Proj construction uses the is Localized Module res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalizedModuleRes.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocalizedModuleRes.lean#L22-L36

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLAlgebraMap
import Definitions.hex_6d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSncStatement
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocallyFiniteFreeLocalizations
import Definitions.hex_c0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqLogDerivationExtendLocalizationAwStatement
import Definitions.hex_8c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqOfLogDerivationExtendEqStatement
import Definitions.hex_15.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizedModuleRes
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LogDerProj
open GlobalTheory GlobalTheory.LogDerProj

theorem GlobalTheory.LogDerProj.isLocalizedModule_res : ∀ {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra R S] (f : R) [IsLocalization.Away f S] (φ : k →+* R), φ.FiniteType → ∀ J : Ideal R, IsLocalizedModule (Submonoid.powers f) (res (S := S) f φ J) := by sorry
