-- Prove2me | Theorems.hex_f0.hex_25.Thm_P2M_GlobalTheory_RhoAdm_untw_val__681479a8963e
-- name    : P2M_GlobalTheory_RhoAdm_untw_val__681479a8963e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:18:38.244534+00:00
-- url     : https://prove2.me/theorems/f0254494-4423-5a57-a196-a701b8c32966
-- title:
--   P2 M Global Theory Rho Adm untw val  681479a8963e: P2 M Global Theory Rho Adm untw val  681479a8963e
-- statement:
--   The P2 M Global Theory Rho Adm untw val  681479a8963e construction uses the P2 M Global Theory Rho Adm untw val  681479a8963e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UntwistedRepresentationOrdinaryTriangularShape.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UntwistedRepresentationOrdinaryTriangularShape.lean#L150-L152

import Mathlib
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixingMulFrobAt
import Definitions.hex_3f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoTwCont
import Definitions.hex_ac.hex_6b.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ValuationIntCastLtOneIff
import Definitions.hex_90.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UntwistedRepresentationOrdinaryTriangularShape
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.CyclotomicQExpansion
open Polynomial
open scoped Matrix MatrixGroups Pointwise
open GlobalTheory GlobalTheory.RhoAdm
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem P2M_GlobalTheory_RhoAdm_untw_val__681479a8963e (e : ℕ) (W : R2 Ω l) (χ : G ℚ Ω →* (Qbar l)ˣ) (s : G ℚ Ω) :
    (unTw W e χ s : Matrix (Fin 2) (Fin 2) (Qbar l)) = (eps l s ^ e * (χ s : Qbar l)⁻¹) • mat W s := by sorry

alias «GlobalTheory».«RhoAdm».«untw_val'» := P2M_GlobalTheory_RhoAdm_untw_val__681479a8963e
