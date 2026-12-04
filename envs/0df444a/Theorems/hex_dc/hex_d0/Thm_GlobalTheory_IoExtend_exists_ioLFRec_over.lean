-- Prove2me | Theorems.hex_dc.hex_d0.Thm_GlobalTheory_IoExtend_exists_ioLFRec_over
-- name    : GlobalTheory.IoExtend.exists_ioLFRec_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:30:45.987024+00:00
-- url     : https://prove2.me/theorems/dcd020a9-e07f-5863-86ae-7c3f808c2570
-- title:
--   Io Extend: exists io LFRec over
-- statement:
--   The Io Extend construction uses the exists io LFRec over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorValuedLiftFieldChange.lean#L263-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorValuedLiftFieldChange.lean#L263-L347

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FieldBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IoExtend

theorem GlobalTheory.IoExtend.exists_ioLFRec_over : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c c' : Coeff l) (hle : c.F ≤ c'.F) (n : ℕ) (Ix : Type) [Fintype Ix] (pl : Ix → (E →+* ℂ)) (lam : Ix → DomWeight n) (a : (E →+* ℂ) × ℕ → ℕ) (io : VVc c lam →ₗ[c.F] MvPolynomial (LtN Dw n) c.F) (hw : VVc c lam), IoLFRec c (fun t => embF c (pl t)) lam a io hw → ∃ (io' : VVc c' lam →ₗ[c'.F] MvPolynomial (LtN Dw n) c'.F) (hw' : VVc c' lam), IoLFRec c' (fun t => embF c' (pl t)) lam a io' hw' ∧ IoOver hle lam io io' := by sorry
