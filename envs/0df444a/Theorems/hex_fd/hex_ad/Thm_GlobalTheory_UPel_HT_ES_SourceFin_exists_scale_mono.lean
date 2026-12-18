-- Prove2me | Theorems.hex_fd.hex_ad.Thm_GlobalTheory_UPel_HT_ES_SourceFin_exists_scale_mono
-- name    : GlobalTheory.UPel.HT.ES.SourceFin.exists_scale_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:38:30.536414+00:00
-- url     : https://prove2.me/theorems/fdad38e7-bf09-54de-aeb4-64c2f1ee578b
-- title:
--   Source Fin: exists scale mono
-- statement:
--   The Source Fin construction uses the exists scale mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePIsogenySourcesAtCharPPoint.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePIsogenySourcesAtCharPPoint.lean#L30-L51

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_2d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogTarget
import Definitions.hex_f8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvExp
import Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyTargetOfPointPairFieldExtension
import Definitions.hex_78.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgClosedEmbeddingsOfFamilyStatement
import Definitions.hex_2d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePIsogenyTargetsAtCharPPointStatement
import Definitions.hex_dc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePIsogenySourcesAtCharPPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0f.hex_8f.Thm_GlobalTheory_CompHt_LieTie_scale
import Theorems.hex_f6.hex_8c.Thm_GlobalTheory_CubeLift_Reduces_scale
import Theorems.hex_59.hex_1a.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_scale
import Theorems.hex_80.hex_94.Thm_GlobalTheory_KeyRoot_IsValAt_scale
import Theorems.hex_78.hex_61.Thm_GlobalTheory_KeyRoot_IsVal_scale
import Theorems.hex_a1.hex_d4.Thm_GlobalTheory_RigidGeneric_Pulls_scale
import Theorems.hex_7e.hex_59.Thm_GlobalTheory_ShortSpanCompare_ValueLaw_scale
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_ZM_SegreCoord_scale
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.SourceFin
open GlobalTheory.UPel.HT.ESDual GlobalTheory.UPel.HT.ES.CorrQF
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}

theorem GlobalTheory.UPel.HT.ES.SourceFin.exists_scale_mono (hN : 0 < N) (hp : N.Coprime p) (M : Model b N) (e : ℕ) :
    ∃ τ : M.X ⟶ M.X, Mono τ ∧ τ ≫ M.s = M.s ∧ Nonempty (ObjMap (scale M.univ e rfl) M.univ τ) := by sorry
