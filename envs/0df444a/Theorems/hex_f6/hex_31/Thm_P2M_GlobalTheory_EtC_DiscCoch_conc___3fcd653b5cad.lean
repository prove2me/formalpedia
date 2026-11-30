-- Prove2me | Theorems.hex_f6.hex_31.Thm_P2M_GlobalTheory_EtC_DiscCoch_conc___3fcd653b5cad
-- name    : P2M_GlobalTheory_EtC_DiscCoch_conc___3fcd653b5cad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:56:59.323383+00:00
-- url     : https://prove2.me/theorems/f6313ed2-b8d7-57e2-afb8-ebe114582e4c
-- title:
--   P2 M Global Theory Et C Disc Coch conc   3fcd653b5cad: P2 M Global Theory Et C Disc Coch conc   3fcd653b5cad
-- statement:
--   The P2 M Global Theory Et C Disc Coch conc   3fcd653b5cad construction uses the P2 M Global Theory Et C Disc Coch conc   3fcd653b5cad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiscreteProjBundleModelCohomologyEquivProdFibre.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiscreteProjBundleModelCohomologyEquivProdFibre.lean#L105-L114

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_3d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPosStatement
import Definitions.hex_6b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheafStatement
import Definitions.hex_ac.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueCochainOnDiscProduct
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteProjBundleModelCohomologyEquivProdFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.DiscCoch
variable {R : Type} [CommRing R] {q N : ℕ} {I : Cx R} {F : PSh}

theorem P2M_GlobalTheory_EtC_DiscCoch_conc___3fcd653b5cad {L : Cx R} {n m : ℤ} (hm : n + 1 = m) (β : Cochain ((chains R).obj (disc.obj F)) L n)
    (hβ : ∀ (p : ℕ) s h U x, ev β (p + 1) s h U x = 0) :
    ∀ (p : ℕ) s h U x, ev (δ n m β) (p + 1) s h U x = 0 := by sorry

alias «GlobalTheory».«EtC».«DiscCoch».«conc_δ» := P2M_GlobalTheory_EtC_DiscCoch_conc___3fcd653b5cad
