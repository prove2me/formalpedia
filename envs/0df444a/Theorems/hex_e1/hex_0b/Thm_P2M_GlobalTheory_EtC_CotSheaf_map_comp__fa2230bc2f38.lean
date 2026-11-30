-- Prove2me | Theorems.hex_e1.hex_0b.Thm_P2M_GlobalTheory_EtC_CotSheaf_map_comp__fa2230bc2f38
-- name    : P2M_GlobalTheory_EtC_CotSheaf_map_comp__fa2230bc2f38
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:45:52.118742+00:00
-- url     : https://prove2.me/theorems/e10b5bd8-eda0-5c21-a6be-e80df7f5e6cf
-- title:
--   P2 M Global Theory Et C Cot Sheaf map comp  fa2230bc2f38: P2 M Global Theory Et C Cot Sheaf map comp  fa2230bc2f38
-- statement:
--   The P2 M Global Theory Et C Cot Sheaf map comp  fa2230bc2f38 construction uses the P2 M Global Theory Et C Cot Sheaf map comp  fa2230bc2f38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjBundleCochainPresheafIsSheaf.lean#L39-L40

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
variable {p : ℕ}

theorem P2M_GlobalTheory_EtC_CotSheaf_map_comp__fa2230bc2f38 {E E' E'' : Spc} (φ : E ⟶ E') (ψ : E' ⟶ E'') {V : Scheme.{0}} (y : Sx E p V) :
    Sx.map (φ ≫ ψ) y = Sx.map ψ (Sx.map φ y) := by sorry

alias «GlobalTheory».«EtC».«CotSheaf».«map_comp'» := P2M_GlobalTheory_EtC_CotSheaf_map_comp__fa2230bc2f38
