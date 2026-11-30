-- Prove2me | Theorems.hex_ed.hex_b5.Thm_GlobalTheory_SmallClosedField_exists_scf_isometry
-- name    : GlobalTheory.SmallClosedField.exists_scf_isometry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:00:12.359667+00:00
-- url     : https://prove2.me/theorems/edb58e40-5cd2-5487-b4d8-476628b15da0
-- title:
--   Small Closed Field: exists scf isometry
-- statement:
--   The Small Closed Field construction uses the exists scf isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsEmbeddingCompleteAlgClosedFixedCarrier.lean#L69-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsEmbeddingCompleteAlgClosedFixedCarrier.lean#L69-L97

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_7f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsCompleteIsAlgClosedAddValuation
import Definitions.hex_e6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEmbeddingCompleteAlgClosedFixedCarrier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.MainNotions.DIV.Cons
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SmallClosedField
open Cardinal

theorem GlobalTheory.SmallClosedField.exists_scf_isometry {p : ℕ} {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [CharZero C] (hp : ‖(p : C)‖ = (p : ℝ)⁻¹) (hC : #C ≤ 𝔠) :
    ∃ (D : SCF p) (e : C →+* ↥D.S), ∀ x, ‖e x‖ = ‖x‖ := by sorry
